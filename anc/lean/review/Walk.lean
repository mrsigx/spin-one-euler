import Lean
open Lean

def main (args : List String) : IO Unit := do
  let moduleName :: roots := args | throw <| IO.userError "module and root names required"
  if roots.isEmpty then throw <| IO.userError "at least one root required"
  initSearchPath (← findSysroot)
  let env ← importModules (loadExts := false) #[{module := moduleName.toName}] {}
  let mut seen : NameSet := {}
  let mut axioms : NameSet := {}
  let mut todo := (roots.map String.toName).toArray
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if !seen.contains n then
      seen := seen.insert n
      let some ci := env.checked.get.find? n | throw <| IO.userError s!"missing {n}"
      if ci.isAxiom then axioms := axioms.insert n
      for dep in ci.getUsedConstantsAsSet do
        if !seen.contains dep then todo := todo.push dep
  IO.println s!"{moduleName}: {roots.length} roots, {seen.size} reachable constants, axioms {axioms.toList}"
  unless axioms.toList.all (fun n => [`propext, `Classical.choice, `Quot.sound].contains n) do
    throw <| IO.userError "unexpected axiom"
