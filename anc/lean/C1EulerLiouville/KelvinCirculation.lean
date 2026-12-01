import C1EulerLiouville.Defs
import C1EulerLiouville.AnalyticBridge
import C1EulerLiouville.BridgeLemmas
import C1EulerLiouville.DriftHead
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open scoped InnerProductSpace Matrix Topology Interval
open Filter Metric Set MeasureTheory

noncomputable section

namespace KelvinCirculation

private lemma hasFDerivAt_half_norm_sq3 {F : Vec3 → Vec3} {DF : Vec3 →L[ℝ] Vec3} {x : Vec3}
    (hF : HasFDerivAt F DF x) :
    HasFDerivAt (fun y : Vec3 => (1 / 2 : ℝ) * ‖F y‖ ^ 2)
      ((InnerProductSpace.toDual ℝ Vec3 (F x)).comp DF) x := by
  have heq : (fun y : Vec3 => (1 / 2 : ℝ) * ‖F y‖ ^ 2) =
      (fun y : Vec3 => (1 / 2 : ℝ) * ⟪F y, F y⟫_ℝ) := by
    ext y; rw [real_inner_self_eq_norm_sq]
  rw [heq]
  refine ((hF.inner ℝ hF).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext δ
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    InnerProductSpace.toDual_apply_apply, fderivInnerCLM_apply, smul_apply, smul_eq_mul]
  rw [real_inner_comm (DF δ) (F x)]
  ring

private lemma hasFDerivAt_modifiedPressure {a b : ℝ} {P : Vec3 → ℝ} {x : Vec3}
    (hP : DifferentiableAt ℝ P x) :
    HasFDerivAt (modifiedPressure a b P)
      (fderiv ℝ P x - (a * b) • InnerProductSpace.toDual ℝ Vec3 x) x := by
  have hnorm : HasFDerivAt (fun y : Vec3 => (a * b / 2) * ‖y‖ ^ 2)
      ((a * b) • InnerProductSpace.toDual ℝ Vec3 x) x := by
    have heq : (fun y : Vec3 => (a * b / 2) * ‖y‖ ^ 2) =
        (fun y : Vec3 => (a * b) * ((1 / 2 : ℝ) * ‖id y‖ ^ 2)) := by
      ext y; simp; ring
    rw [heq]
    refine ((hasFDerivAt_half_norm_sq3 (hasFDerivAt_id x)).const_mul (a * b)).congr_fderiv ?_
    ext δ
    simp
  exact hP.hasFDerivAt.sub hnorm

private lemma fderiv_drift_self {a b : ℝ} {V : Vec3 → Vec3} {P : Vec3 → ℝ}
    (hsol : ProfileSolution a b V P) (y : Vec3) :
    (fderiv ℝ (drift b V) y) (drift b V y) =
      -(a - b) • drift b V y - grad3 P y + (a * b) • y := by
  rcases hsol with ⟨hV, _, _, hmom⟩
  have hB_fd : HasFDerivAt (drift b V)
      (b • ContinuousLinearMap.id ℝ Vec3 + fderiv ℝ V y) y := by
    have heq : drift b V = (fun z : Vec3 => b • z) + V := by ext z i; simp [drift]
    rw [heq]
    exact ((hasFDerivAt_id y).const_smul b).add ((hV.differentiable one_ne_zero y).hasFDerivAt)
  rw [hB_fd.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply]
  have hm := hmom y
  unfold momRes at hm
  have hdV : (fderiv ℝ V y) (drift b V y) = -(a • V y + grad3 P y) :=
    eq_neg_of_add_eq_zero_left (by abel_nf at hm ⊢; exact hm)
  have hVy : V y = drift b V y - b • y := by simp [drift]
  rw [hdV, hVy]
  ext i
  simp [drift]
  ring

/-- Kelvin potential `ψ(y) := (1 / 2) * ‖B y‖ ^ 2 - modifiedPressure a b P y`. -/
def kelvinPotential (a b : ℝ) (V : Vec3 → Vec3) (P : Vec3 → ℝ) (y : Vec3) : ℝ :=
  (1 / 2 : ℝ) * ‖drift b V y‖ ^ 2 - modifiedPressure a b P y

private lemma hasFDerivAt_kelvinPotential {a b : ℝ} {V : Vec3 → Vec3} {P : Vec3 → ℝ}
    (hsol : ProfileSolution a b V P) (y : Vec3) :
    HasFDerivAt (kelvinPotential a b V P)
      (((InnerProductSpace.toDual ℝ Vec3 (drift b V y)).comp (fderiv ℝ (drift b V) y)) -
        (fderiv ℝ P y - (a * b) • InnerProductSpace.toDual ℝ Vec3 y)) y := by
  have hB : DifferentiableAt ℝ (drift b V) y :=
    (contDiff_drift b hsol.1).differentiable one_ne_zero y
  have hP : DifferentiableAt ℝ P y := hsol.2.1.differentiable one_ne_zero y
  exact (hasFDerivAt_half_norm_sq3 hB.hasFDerivAt).sub (hasFDerivAt_modifiedPressure hP)

/-- Transported line integral along the straight segment `s ↦ p₀ + s • e` (`s ∈ [0, r]`). -/
def segCirc (b : ℝ) (V : Vec3 → Vec3) (flow : CompleteC1Flow (drift b V))
    (p₀ e : Vec3) (r t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..r,
    ⟪drift b V (flow.Φ t (p₀ + s • e)), (fderiv ℝ (flow.Φ t) (p₀ + s • e)) e⟫_ℝ

/-- Time derivative of `segCirc`: `segCirc' = -(a - b) * segCirc + ψ(Φ_t(p₀ + r•e)) - ψ(Φ_t(p₀))`. -/
theorem hasDerivAt_segCirc {a b : ℝ} {V : Vec3 → Vec3} {P : Vec3 → ℝ}
    (hsol : ProfileSolution a b V P) (flow : CompleteC1Flow (drift b V))
    (p₀ e : Vec3) (r t₀ : ℝ) :
    HasDerivAt (segCirc b V flow p₀ e r)
      (-(a - b) * segCirc b V flow p₀ e r t₀ +
        (kelvinPotential a b V P (flow.Φ t₀ (p₀ + r • e)) -
          kelvinPotential a b V P (flow.Φ t₀ p₀))) t₀ := by
  have hB : ContDiff ℝ 1 (drift b V) := contDiff_drift b hsol.1
  have hB_diff : Differentiable ℝ (drift b V) := hB.differentiable one_ne_zero
  have hB_cont : Continuous (drift b V) := hB.continuous
  have hDB_cont : Continuous (fderiv ℝ (drift b V)) := hB.continuous_fderiv one_ne_zero
  set γ : ℝ → Vec3 := fun s => p₀ + s • e
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  set F : ℝ → ℝ → ℝ := fun t s =>
    ⟪drift b V (flow.Φ t (γ s)), (fderiv ℝ (flow.Φ t) (γ s)) e⟫_ℝ
  set F' : ℝ → ℝ → ℝ := fun t s =>
    ⟪(fderiv ℝ (drift b V) (flow.Φ t (γ s))) (drift b V (flow.Φ t (γ s))),
        (fderiv ℝ (flow.Φ t) (γ s)) e⟫_ℝ +
      ⟪drift b V (flow.Φ t (γ s)),
        (fderiv ℝ (drift b V) (flow.Φ t (γ s))) ((fderiv ℝ (flow.Φ t) (γ s)) e)⟫_ℝ
  have hΓ_cont : Continuous (fun q : ℝ × ℝ => flow.Φ q.1 (γ q.2)) :=
    flow.h_cont_joint.comp (continuous_fst.prodMk (hγ_cont.comp continuous_snd))
  have hDΓ_cont : Continuous (fun q : ℝ × ℝ => (fderiv ℝ (flow.Φ q.1) (γ q.2)) e) :=
    (flow.h_cont_fderiv_joint.comp (continuous_fst.prodMk (hγ_cont.comp continuous_snd))).clm_apply
      continuous_const
  have hF_cont : Continuous (Function.uncurry F) :=
    Continuous.inner (hB_cont.comp hΓ_cont) hDΓ_cont
  have hF'_cont : Continuous (Function.uncurry F') := by
    refine Continuous.add ?_ ?_
    · exact Continuous.inner (((hDB_cont.comp hΓ_cont).clm_apply (hB_cont.comp hΓ_cont))) hDΓ_cont
    · exact Continuous.inner (hB_cont.comp hΓ_cont)
        (((hDB_cont.comp hΓ_cont).clm_apply hDΓ_cont))
  have hF_deriv : ∀ (t s : ℝ), HasDerivAt (fun τ => F τ s) (F' t s) t := by
    intro t s
    have hd1 : HasDerivAt (fun τ => drift b V (flow.Φ τ (γ s)))
        ((fderiv ℝ (drift b V) (flow.Φ t (γ s))) (drift b V (flow.Φ t (γ s)))) t := by
      exact ((hB_diff (flow.Φ t (γ s))).hasFDerivAt).comp_hasDerivAt t (flow.h_ode t (γ s))
    have hd2_raw := (flow.h_var_ode t (γ s)).clm_apply (hasDerivAt_const t e)
    have hd2 : HasDerivAt (fun τ => (fderiv ℝ (flow.Φ τ) (γ s)) e)
        ((fderiv ℝ (drift b V) (flow.Φ t (γ s))) ((fderiv ℝ (flow.Φ t) (γ s)) e)) t := by
      simpa using hd2_raw
    exact (hd1.inner ℝ hd2).congr_deriv (by dsimp [F']; ring)
  have hbox_comp : IsCompact (closedBall t₀ 1 ×ˢ uIcc 0 r) :=
    (isCompact_closedBall t₀ 1).prod isCompact_uIcc
  rcases (hbox_comp.image (hF'_cont.norm)).bddAbove with ⟨M₀, hM₀⟩
  set M_b : ℝ := max 0 M₀ + 1
  have hleib := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (x₀ := t₀) (s := closedBall t₀ 1) (a := 0) (b := r) (μ := volume)
    (bound := fun _ => M_b)
    (closedBall_mem_nhds t₀ one_pos)
    (Eventually.of_forall fun t =>
      (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ((hF_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 r)
    ((hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Eventually.of_forall fun s hs t ht => by
      have hm := hM₀ ⟨(t, s), ⟨ht, uIoc_subset_uIcc hs⟩, rfl⟩
      dsimp [Function.uncurry] at hm
      dsimp [M_b]; linarith [le_max_right (0 : ℝ) M₀])
    (intervalIntegrable_const)
    (Eventually.of_forall fun s _ t _ => hF_deriv t s)
  refine hleib.2.congr_deriv ?_
  set ψ_s : ℝ → ℝ := fun s => kelvinPotential a b V P (flow.Φ t₀ (γ s))
  set ψ_s' : ℝ → ℝ := fun s =>
    ⟪drift b V (flow.Φ t₀ (γ s)),
        (fderiv ℝ (drift b V) (flow.Φ t₀ (γ s))) ((fderiv ℝ (flow.Φ t₀) (γ s)) e)⟫_ℝ -
      ⟪grad3 P (flow.Φ t₀ (γ s)) - (a * b) • (flow.Φ t₀ (γ s)),
        (fderiv ℝ (flow.Φ t₀) (γ s)) e⟫_ℝ
  have hF'_split : ∀ s : ℝ, F' t₀ s = -(a - b) * F t₀ s + ψ_s' s := by
    intro s
    dsimp [F', F, ψ_s']
    rw [fderiv_drift_self hsol (flow.Φ t₀ (γ s))]
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left]
    ring
  have hψ_deriv : ∀ s : ℝ, HasDerivAt ψ_s (ψ_s' s) s := by
    intro s
    have hγ_d : HasDerivAt γ e s := by
      dsimp [γ]
      exact ((hasDerivAt_const s p₀).add ((hasDerivAt_id s).smul_const e)).congr_deriv (by simp)
    have hΦ_d : HasDerivAt (fun τ => flow.Φ t₀ (γ τ))
        ((fderiv ℝ (flow.Φ t₀) (γ s)) e) s :=
      (((flow.h_contDiff_space t₀).differentiable one_ne_zero (γ s)).hasFDerivAt).comp_hasDerivAt
        s hγ_d
    have hψ_fd := hasFDerivAt_kelvinPotential hsol (flow.Φ t₀ (γ s))
    have hcomp := hψ_fd.comp_hasDerivAt s hΦ_d
    refine hcomp.congr_deriv ?_
    simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      InnerProductSpace.toDual_apply_apply, smul_eq_mul, ← inner_grad3 P (flow.Φ t₀ (γ s))]
    dsimp [ψ_s']
    simp only [inner_sub_left, real_inner_smul_left]
  have hint_F : IntervalIntegrable (F t₀) volume 0 r :=
    (hF_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 r
  have hint_ψ' : IntervalIntegrable ψ_s' volume 0 r := by
    have heq_ψ' : ψ_s' = fun s => F' t₀ s + (a - b) * F t₀ s := by
      ext s; linarith [hF'_split s]
    rw [heq_ψ']
    exact hleib.1.add (hint_F.const_mul (a - b))
  have h_int_eq : (∫ s in (0 : ℝ)..r, F' t₀ s) =
      ∫ s in (0 : ℝ)..r, (-(a - b) * F t₀ s + ψ_s' s) :=
    intervalIntegral.integral_congr fun s _ => hF'_split s
  rw [h_int_eq, intervalIntegral.integral_add (hint_F.const_mul (-(a - b))) hint_ψ',
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hψ_deriv s) hint_ψ']
  dsimp [segCirc, F, ψ_s, γ]
  simp only [zero_smul, add_zero]

/-- Transported circulation around the boundary of the square `[0, r]²` spanned by `(e_u, e_v)` at `x`. -/
def squareCirc (b : ℝ) (V : Vec3 → Vec3) (flow : CompleteC1Flow (drift b V))
    (x e_u e_v : Vec3) (r t : ℝ) : ℝ :=
  segCirc b V flow x e_u r t +
    segCirc b V flow (x + r • e_u) e_v r t -
    segCirc b V flow (x + r • e_v) e_u r t -
    segCirc b V flow x e_v r t

/-- Exact Kelvin decay for any transported square loop:
`squareCirc x e_u e_v r t = exp (-(a - b) * t) * squareCirc x e_u e_v r 0`. -/
theorem squareCirc_eq_exp_mul_zero {a b : ℝ} {V : Vec3 → Vec3} {P : Vec3 → ℝ}
    (hsol : ProfileSolution a b V P) (flow : CompleteC1Flow (drift b V))
    (x e_u e_v : Vec3) (r t : ℝ) :
    squareCirc b V flow x e_u e_v r t =
      Real.exp (-(a - b) * t) * squareCirc b V flow x e_u e_v r 0 := by
  set C_fn : ℝ → ℝ := squareCirc b V flow x e_u e_v r
  have hC_deriv : ∀ s : ℝ, HasDerivAt C_fn (-(a - b) * C_fn s) s := by
    intro s
    have hd1 := hasDerivAt_segCirc hsol flow x e_u r s
    have hd2 := hasDerivAt_segCirc hsol flow (x + r • e_u) e_v r s
    have hd3 := hasDerivAt_segCirc hsol flow (x + r • e_v) e_u r s
    have hd4 := hasDerivAt_segCirc hsol flow x e_v r s
    have h_corner : (x + r • e_u) + r • e_v = (x + r • e_v) + r • e_u := by abel
    refine (((hd1.add hd2).sub hd3).sub hd4).congr_deriv ?_
    dsimp [C_fn, squareCirc]
    rw [h_corner]
    ring
  set g : ℝ → ℝ := fun s => C_fn s * Real.exp ((a - b) * s)
  have hg_deriv : ∀ s : ℝ, HasDerivAt g 0 s := by
    intro s
    have hlin : HasDerivAt (fun τ : ℝ => (a - b) * τ) (a - b) s := by
      simpa using (hasDerivAt_id s).const_mul (a - b)
    have hexp : HasDerivAt (fun τ => Real.exp ((a - b) * τ))
        ((a - b) * Real.exp ((a - b) * s)) s :=
      ((Real.hasDerivAt_exp ((a - b) * s)).comp s hlin).congr_deriv (by ring)
    exact ((hC_deriv s).mul hexp).congr_deriv (by ring)
  have hg_const : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun s => (hg_deriv s).differentiableAt)
      (fun s => (hg_deriv s).deriv) t 0
  have hg0 : g 0 = C_fn 0 := by
    dsimp [g]
    rw [mul_zero, Real.exp_zero, mul_one]
  rw [hg0] at hg_const
  have hm := congrArg (fun u => Real.exp (-(a - b) * t) * u) hg_const
  dsimp [g] at hm
  have hlhs : Real.exp (-(a - b) * t) * (C_fn t * Real.exp ((a - b) * t)) = C_fn t := by
    rw [← mul_assoc, mul_comm (Real.exp (-(a - b) * t)) (C_fn t), mul_assoc, ← Real.exp_add]
    have h0 : -(a - b) * t + (a - b) * t = 0 := by ring
    rw [h0, Real.exp_zero, mul_one]
  rwa [hlhs] at hm

end KelvinCirculation
end
