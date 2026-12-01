#!/usr/bin/env python3
"""Standalone verifier for the Lean 4.33.1 (Mathlib) formalization in anc/lean/.

Run from anc/lean/ with assertions enabled:
    python3 -I -B verify_lean.py

Refuses -O and -OO optimized invocations (exit code 2) so assertions cannot be stripped.
"""
from __future__ import annotations

import sys

if not __debug__ or getattr(sys.flags, "optimize", 0) > 0:
    sys.stderr.write("REFUSED: verify_lean.py must not run under Python -O/-OO.\n")
    raise SystemExit(2)

import hashlib
import json
import os
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parent

EXPECTED_FROZEN_SIG_SHA = "a299f2fc51ea6a1b3f00d623b9be3e8e99f52527633a84b13d968b7867250b45"
EXPECTED_DEFS_SHA = "7c841d150db0e43f32c9a9344626e5fb95b3af953ed6cb3ad460f564cd4cdecd"
EXPECTED_BRIDGE_SHA = "f604075654b0146d297321bfa0ec9088b48388ac2198905b31cad31a69ad449b"
EXPECTED_WALK_SHA = "3d292f09bda80b7c94d5bd685ab179ff0653849a47da70f18d865ad37452ba27"
EXPECTED_MATHLIB_REV = "0df444a360eaa60ab8c11dca51a86af692955474"
EXPECTED_REACHABLE_CONSTANTS = 54291

EXPECTED_LEAN_RELPATHS: tuple[str, ...] = (
    "C1EulerLiouville.lean",
    "C1EulerLiouville/AdaptedDischarge.lean",
    "C1EulerLiouville/AdaptedPlane.lean",
    "C1EulerLiouville/AlgebraAndSuite7.lean",
    "C1EulerLiouville/AnalyticBridge.lean",
    "C1EulerLiouville/AuditM1.lean",
    "C1EulerLiouville/AuditM2.lean",
    "C1EulerLiouville/AuditM3.lean",
    "C1EulerLiouville/BridgeLemmas.lean",
    "C1EulerLiouville/CauchyWeberConstruction.lean",
    "C1EulerLiouville/Confinement.lean",
    "C1EulerLiouville/Defs.lean",
    "C1EulerLiouville/DriftHead.lean",
    "C1EulerLiouville/ExpBlocks.lean",
    "C1EulerLiouville/FlowConstruction.lean",
    "C1EulerLiouville/FlowCutoff.lean",
    "C1EulerLiouville/FlowVariational.lean",
    "C1EulerLiouville/HarmonicEstimate.lean",
    "C1EulerLiouville/HarmonicMeanValue.lean",
    "C1EulerLiouville/InvariantPlane.lean",
    "C1EulerLiouville/JacobiFormula.lean",
    "C1EulerLiouville/KelvinCirculation.lean",
    "C1EulerLiouville/Main.lean",
    "C1EulerLiouville/MainM1.lean",
    "C1EulerLiouville/MainM2.lean",
    "C1EulerLiouville/MixedPlane.lean",
    "C1EulerLiouville/MixedRoots.lean",
    "C1EulerLiouville/NullBasin.lean",
    "C1EulerLiouville/ProbeM0.lean",
    "C1EulerLiouville/Rank2Axis.lean",
    "C1EulerLiouville/Rank2Chart.lean",
    "C1EulerLiouville/Rank2Discharge.lean",
    "C1EulerLiouville/Rank2Head.lean",
    "C1EulerLiouville/Rank2LimitSet.lean",
    "C1EulerLiouville/RealJordan3x3.lean",
    "C1EulerLiouville/SmoothMollifier.lean",
    "C1EulerLiouville/Spectrum.lean",
    "C1EulerLiouville/SquareStokes.lean",
    "C1EulerLiouville/StablePlane.lean",
)

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
BANNED_TOKEN_RE = re.compile(
    r"\b(sorry|admit|axiom|unsafe|opaque|partial|implemented_by|extern|native_decide|ofReduceBool|trustCompiler)\b"
)
PRINT_AXIOMS_LINE_RE = re.compile(r"^\s*#print\s+axioms\s+[A-Za-z0-9_.']+\s*$")


def sha256_file(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest().lower()


def strip_strings_and_comments(src: str, allow_print_axioms: bool) -> str:
    """Source-level lint helper: strip ordinary string/char literals and comments before regex scan.

    Note: soundness of the 42 exported theorems rests on `#print axioms`, `review/Walk.lean`
    transitive `env.checked` constant-closure traversal, and `leanchecker` kernel replay.
    """
    lines_filtered = [
        "" if (allow_print_axioms and PRINT_AXIOMS_LINE_RE.match(ln)) else ln
        for ln in src.splitlines()
    ]
    s = "\n".join(lines_filtered)
    out: list[str] = []
    i = 0
    n = len(s)
    block_depth = 0
    in_line_comment = False
    in_string = False
    in_char = False

    while i < n:
        ch = s[i]
        nxt = s[i + 1] if i + 1 < n else ""
        if in_line_comment:
            if ch == "\n":
                in_line_comment = False
                out.append("\n")
            i += 1
            continue
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
                continue
            if ch == "-" and nxt == "/":
                block_depth -= 1
                out.append(" ")
                i += 2
                continue
            if ch == "\n":
                out.append("\n")
            i += 1
            continue
        if in_string:
            if ch == "\\":
                i += 2
                continue
            if ch == '"':
                in_string = False
                out.append(" ")
            elif ch == "\n":
                out.append("\n")
            i += 1
            continue
        if in_char:
            if ch == "\\":
                i += 2
                continue
            if ch == "'":
                in_char = False
            i += 1
            continue
        if ch == '"':
            in_string = True
            out.append(" ")
            i += 1
            continue
        if ch == "'" and i + 2 < n and (s[i + 1] == "\\" or s[i + 2] == "'"):
            in_char = True
            out.append(" ")
            i += 1
            continue
        if ch == "-" and nxt == "-":
            in_line_comment = True
            out.append(" ")
            i += 2
            continue
        if ch == "/" and nxt == "-":
            block_depth = 1
            out.append(" ")
            i += 2
            continue
        out.append(ch)
        i += 1

    if block_depth != 0 or in_string or in_char:
        raise RuntimeError(f"Unclosed comment ({block_depth}), string ({in_string}), or char ({in_char})")
    return "".join(out)


def render_audit_m3(frozen: dict) -> str:
    lines = [
        "-- Mechanically generated from FROZEN-SIGNATURES.json by scripts/audit_lean.py",
        "import C1EulerLiouville.Main",
        "",
        "open scoped InnerProductSpace Matrix",
        "",
        "noncomputable section",
        "",
    ]
    for exp in frozen["exports"]:
        b = (" " + exp["binders"]) if exp["binders"] else ""
        args = (" " + " ".join(exp["arg_names"])) if exp["arg_names"] else ""
        lines.append(f"example{b} :\n    {exp['type']} :=\n  @{exp['name']}{args}")
        lines.append(f"#print axioms {exp['name']}")
        lines.append("")
    lines.append("end")
    return "\n".join(lines) + "\n"


def parse_print_axioms(stdout_txt: str) -> dict[str, list[str]]:
    res: dict[str, list[str]] = {}
    for ln in stdout_txt.splitlines():
        s = re.sub(r"^info:\s+[^:]+:\d+:\d+:\s+", "", ln.strip())
        m_none = re.match(r"^'([^']+)' does not depend on any axioms$", s)
        if m_none:
            res[m_none.group(1)] = []
            continue
        m_dep = re.match(r"^'([^']+)' depends on axioms: \[(.*)\]$", s)
        if m_dep:
            res[m_dep.group(1)] = [a.strip() for a in m_dep.group(2).split(",") if a.strip()]
    return res


def run_checked(cmd: list[str]) -> str:
    cp = subprocess.run(cmd, cwd=str(ROOT), capture_output=True, text=True, encoding="utf-8")
    combined = cp.stdout + (("\n" + cp.stderr) if cp.stderr.strip() else "")
    if cp.returncode != 0:
        raise RuntimeError(f"Command failed ({cp.returncode}): {' '.join(cmd)}\n{combined}")
    if re.search(r"\bwarning:|\u26a0", combined, re.I):
        raise RuntimeError(f"Compiler/Lake warning detected in {' '.join(cmd)}:\n{combined}")
    return cp.stdout


def main() -> int:
    assert sha256_file(ROOT / "FROZEN-SIGNATURES.json") == EXPECTED_FROZEN_SIG_SHA, "FROZEN-SIGNATURES.json hash mismatch"
    assert sha256_file(ROOT / "C1EulerLiouville" / "Defs.lean") == EXPECTED_DEFS_SHA, "Defs.lean hash mismatch"
    assert sha256_file(ROOT / "C1EulerLiouville" / "AnalyticBridge.lean") == EXPECTED_BRIDGE_SHA, "AnalyticBridge.lean hash mismatch"
    assert sha256_file(ROOT / "review" / "Walk.lean") == EXPECTED_WALK_SHA, "review/Walk.lean hash mismatch"

    frozen = json.loads((ROOT / "FROZEN-SIGNATURES.json").read_text(encoding="utf-8"))
    manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    assert (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip() == frozen["toolchain"], "lean-toolchain mismatch"
    pkgs = {p["name"]: p["rev"] for p in manifest["packages"]}
    assert pkgs.get("mathlib") == EXPECTED_MATHLIB_REV, "lake-manifest.json mathlib rev mismatch"

    expected_audit = render_audit_m3(frozen).encode("utf-8")
    assert (ROOT / "C1EulerLiouville" / "AuditM3.lean").read_bytes() == expected_audit, "AuditM3.lean differs from rendered FROZEN-SIGNATURES.json"

    discovered_lean = sorted(
        p.relative_to(ROOT).as_posix()
        for p in ROOT.rglob("*.lean")
        if ".lake" not in p.relative_to(ROOT).parts
    )
    expected_all_lean = sorted([*EXPECTED_LEAN_RELPATHS, "review/Walk.lean"])
    assert discovered_lean == expected_all_lean, f"Lean file inventory mismatch: {discovered_lean} != {expected_all_lean}"

    lean_files = [ROOT / Path(rel) for rel in EXPECTED_LEAN_RELPATHS]
    assert len(lean_files) == 39
    for lf in lean_files:
        rel = lf.relative_to(ROOT).as_posix()
        allow_pa = lf.name.startswith("AuditM") or lf.name == "ProbeM0.lean"
        cleaned = strip_strings_and_comments(lf.read_text(encoding="utf-8"), allow_print_axioms=allow_pa)
        for lineno, cln in enumerate(cleaned.splitlines(), start=1):
            m = BANNED_TOKEN_RE.search(cln)
            if m:
                raise RuntimeError(f"Forbidden token {m.group(1)!r} in {rel}:{lineno}: {cln.strip()}")

    ver_out = run_checked(["lean", "--version"]).strip()
    assert ver_out.startswith("Lean (version 4.33.1,"), f"Unexpected Lean version: {ver_out}"

    modules = [".".join(Path(rel).with_suffix("").parts) for rel in EXPECTED_LEAN_RELPATHS]
    names = [e["name"] for e in frozen["exports"]]
    assert len(names) == 42

    threads = os.environ.get("LEAN_NUM_THREADS", "4")
    run_checked(["lake", "build", "--no-build", "Mathlib"])
    run_checked(["lake", "build", "--no-ansi", "--wfail", *modules])
    ax_out = run_checked([
        "lake", "env", "lean", "-j", threads,
        "-DwarningAsError=true", "-DautoImplicit=false", "-DmaxSynthPendingDepth=3",
        "C1EulerLiouville/AuditM3.lean",
    ])
    ax_lines = [ln for ln in ax_out.splitlines() if ln.strip()]
    ax_map = parse_print_axioms("\n".join(ax_lines))
    assert len(ax_lines) == len(ax_map) == 42 and list(ax_map) == names, "Incomplete or misordered #print axioms output"
    for decl, axs in ax_map.items():
        assert set(axs) <= ALLOWED_AXIOMS, f"Disallowed axioms on {decl}: {axs}"

    walk_out = run_checked(["lake", "env", "lean", "--run", "review/Walk.lean", "C1EulerLiouville.Main", *names]).strip()
    walk_m = re.match(r"^C1EulerLiouville\.Main: 42 roots, (\d+) reachable constants, axioms \[(.*)\]$", walk_out)
    assert walk_m, f"Unexpected Walk.lean output: {walk_out}"
    rcount = int(walk_m.group(1))
    if os.environ.get("VERIFY_LEAN_ALLOW_COUNT_DRIFT") != "1":
        assert rcount == EXPECTED_REACHABLE_CONSTANTS, f"Expected {EXPECTED_REACHABLE_CONSTANTS} reachable constants, got {rcount}"
    walk_axs = {a.strip() for a in walk_m.group(2).split(",") if a.strip()}
    assert walk_axs <= ALLOWED_AXIOMS, f"Disallowed reachable axioms: {walk_axs}"

    for mod in modules:
        run_checked(["lake", "env", "leanchecker", mod])

    print(
        f"LEAN_M3_VERIFY_PASS: 42/42 exports, {len(modules)}/39 leanchecker replays, "
        f"{rcount} reachable constants, 0 warnings"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
