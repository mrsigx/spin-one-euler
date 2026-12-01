import C1EulerLiouville.Defs
import C1EulerLiouville.BridgeLemmas
import C1EulerLiouville.Confinement
import C1EulerLiouville.DriftHead
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.MeanValue

open scoped InnerProductSpace NNReal Topology
open Filter Metric Set

noncomputable section

namespace FlowCutoff

/-- Sublinearity of `V` implies a global linear-growth bound on `drift b V`. -/
theorem drift_linear_growth {b : ℝ} (hb : 0 < b) {V : Vec3 → Vec3}
    (hV : ContDiff ℝ 1 V) (hsub : Sublinear V) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Vec3, ‖drift b V x‖ ≤ C * (1 + ‖x‖) := by
  rcases (sublinear_iff_forall_eps.mp hsub) 1 one_pos with ⟨R₀, hR₀_pos, hR₀⟩
  let _ := hR₀_pos
  have hcomp : IsCompact ((fun y : Vec3 => ‖V y‖) '' closedBall (0 : Vec3) R₀) :=
    (isCompact_closedBall (0 : Vec3) R₀).image hV.continuous.norm
  rcases hcomp.bddAbove with ⟨M₀, hM₀⟩
  set C : ℝ := b + max 0 M₀ + 1
  refine ⟨C, by positivity, fun x => ?_⟩
  have hVx : ‖V x‖ ≤ max 0 M₀ + ‖x‖ := by
    by_cases hx : ‖x‖ ≤ R₀
    · have hmem : x ∈ closedBall (0 : Vec3) R₀ := by rwa [mem_closedBall, dist_zero_right]
      have hm := hM₀ ⟨x, hmem, rfl⟩
      linarith [le_max_right (0 : ℝ) M₀, norm_nonneg x]
    · have hm := hR₀ x (le_of_not_ge hx)
      linarith [le_max_left (0 : ℝ) M₀]
  have hdr : ‖drift b V x‖ ≤ b * ‖x‖ + ‖V x‖ := by
    unfold drift
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hb.le]
  calc
    ‖drift b V x‖ ≤ b * ‖x‖ + (max 0 M₀ + ‖x‖) := by linarith
    _ ≤ C * (1 + ‖x‖) := by
      dsimp [C]
      nlinarith [norm_nonneg x, le_max_left (0 : ℝ) M₀]

/-- Explicit two-sided Grönwall confinement radius on `[-T, T]` from `closedBall 0 R`. -/
def aprioriRadius (C R T : ℝ) : ℝ :=
  Real.sqrt ((1 + R ^ 2) * Real.exp (4 * C * T))

theorem le_aprioriRadius {C R T : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R) (hT : 0 ≤ T) :
    R ≤ aprioriRadius C R T := by
  unfold aprioriRadius
  have h1 : R ^ 2 ≤ (1 + R ^ 2) * Real.exp (4 * C * T) := by
    have hexp : 1 ≤ Real.exp (4 * C * T) := Real.one_le_exp (by positivity)
    nlinarith
  exact (Real.sqrt_sq hR).symm.trans_le (Real.sqrt_le_sqrt h1)

theorem aprioriRadius_nonneg {C R T : ℝ} : 0 ≤ aprioriRadius C R T :=
  Real.sqrt_nonneg _

/-- Forward `[0, T]` energy confinement under `‖G y‖ ≤ C * (1 + ‖y‖)`. -/
private lemma forward_linear_growth_bound {G : Vec3 → Vec3} {C R T : ℝ}
    (hC : 0 < C) (_hT : 0 ≤ T)
    (hG_lin : ∀ y : Vec3, ‖G y‖ ≤ C * (1 + ‖y‖))
    {γ : ℝ → Vec3} (hγ0 : ‖γ 0‖ ≤ R)
    (hγ_cont : ContinuousOn γ (Icc 0 T))
    (hγ_ode : ∀ t ∈ Ioo 0 T, HasDerivAt γ (G (γ t)) t) :
    ∀ t ∈ Icc 0 T, ‖γ t‖ ≤ aprioriRadius C R T := by
  set φ : ℝ → ℝ := fun s => (1 + ‖γ s‖ ^ 2) * Real.exp (-4 * C * s)
  set φ' : ℝ → ℝ := fun s =>
    (2 * ⟪γ s, G (γ s)⟫_ℝ) * Real.exp (-4 * C * s) +
      (1 + ‖γ s‖ ^ 2) * ((-4 * C) * Real.exp (-4 * C * s))
  have hφ_cont : ContinuousOn φ (Icc 0 T) := by
    refine ContinuousOn.mul (continuousOn_const.add (hγ_cont.norm.pow 2)) ?_
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hφ_deriv : ∀ s ∈ Ioo 0 T, HasDerivAt φ (φ' s) s ∧ φ' s ≤ 0 := by
    intro s hs
    have hd_norm := hasDerivAt_norm_sq_comp (hγ_ode s hs)
    have hd1 : HasDerivAt (fun τ => 1 + ‖γ τ‖ ^ 2) (2 * ⟪γ s, G (γ s)⟫_ℝ) s :=
      hd_norm.const_add 1
    have hd2 : HasDerivAt (fun τ => Real.exp (-4 * C * τ))
        ((-4 * C) * Real.exp (-4 * C * s)) s := by
      have hlin : HasDerivAt (fun τ : ℝ => -4 * C * τ) (-4 * C) s := by
        simpa using (hasDerivAt_id s).const_mul (-4 * C)
      have hc := (Real.hasDerivAt_exp (-4 * C * s)).comp s hlin
      exact hc.congr_deriv (by ring)
    refine ⟨hd1.mul hd2, ?_⟩
    have hcs : ⟪γ s, G (γ s)⟫_ℝ ≤ ‖γ s‖ * ‖G (γ s)‖ :=
      (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    have hGl := hG_lin (γ s)
    have hmul : ‖γ s‖ * ‖G (γ s)‖ ≤ ‖γ s‖ * (C * (1 + ‖γ s‖)) :=
      mul_le_mul_of_nonneg_left hGl (norm_nonneg _)
    have hquad : 2 * (‖γ s‖ * (C * (1 + ‖γ s‖))) ≤ 4 * C * (1 + ‖γ s‖ ^ 2) := by
      have hsq : 0 ≤ (1 - ‖γ s‖) ^ 2 := sq_nonneg _
      nlinarith [norm_nonneg (γ s)]
    have h_inner_le : 2 * ⟪γ s, G (γ s)⟫_ℝ ≤ 4 * C * (1 + ‖γ s‖ ^ 2) := by linarith
    have hexp_pos : 0 < Real.exp (-4 * C * s) := Real.exp_pos _
    dsimp [φ']
    nlinarith
  intro t ht
  have hφ_le : φ t ≤ φ 0 := by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · exact le_rfl
    · by_contra! hgt
      rcases exists_hasDerivAt_eq_slope φ φ' ht_pos
        (hφ_cont.mono (Icc_subset_Icc_right ht.2))
        (fun s hs => (hφ_deriv s ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩).1) with ⟨c, hc_mem, hc_eq⟩
      have hc' : c ∈ Ioo 0 T := ⟨hc_mem.1, lt_of_lt_of_le hc_mem.2 ht.2⟩
      have hd_nonpos : (φ t - φ 0) / (t - 0) ≤ 0 := by
        rw [← hc_eq]
        exact (hφ_deriv c hc').2
      have h_pos_slope : 0 < (φ t - φ 0) / (t - 0) := div_pos (by linarith) (by linarith)
      linarith
  have hφ0 : φ 0 ≤ 1 + R ^ 2 := by
    dsimp [φ]
    rw [mul_zero, Real.exp_zero, mul_one]
    have hsq : ‖γ 0‖ ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith [norm_nonneg (γ 0)]) hγ0
    linarith
  have h_bound_t : 1 + ‖γ t‖ ^ 2 ≤ (1 + R ^ 2) * Real.exp (4 * C * t) := by
    have hm := mul_le_mul_of_nonneg_right (hφ_le.trans hφ0) (Real.exp_pos (4 * C * t)).le
    dsimp [φ] at hm
    rw [mul_assoc, ← Real.exp_add] at hm
    have hzero : -4 * C * t + 4 * C * t = 0 := by ring
    simpa [hzero] using hm
  have h_bound_T : ‖γ t‖ ^ 2 ≤ (1 + R ^ 2) * Real.exp (4 * C * T) := by
    have hexp_mono : Real.exp (4 * C * t) ≤ Real.exp (4 * C * T) :=
      Real.exp_le_exp.mpr (by nlinarith [ht.2])
    have hm := mul_le_mul_of_nonneg_left hexp_mono (by positivity : 0 ≤ 1 + R ^ 2)
    linarith
  exact (Real.sqrt_sq (norm_nonneg (γ t))).symm.trans_le (Real.sqrt_le_sqrt h_bound_T)

/-- Two-sided `[-T, T]` confinement under `‖G y‖ ≤ C * (1 + ‖y‖)`. -/
theorem two_sided_linear_growth_bound {G : Vec3 → Vec3} {C R T : ℝ}
    (hC : 0 < C) (hT : 0 ≤ T)
    (hG_lin : ∀ y : Vec3, ‖G y‖ ≤ C * (1 + ‖y‖))
    {γ : ℝ → Vec3} (hγ0 : ‖γ 0‖ ≤ R)
    (hγ_cont : ContinuousOn γ (Icc (-T) T))
    (hγ_ode : ∀ t ∈ Ioo (-T) T, HasDerivAt γ (G (γ t)) t) :
    ∀ t ∈ Icc (-T) T, ‖γ t‖ ≤ aprioriRadius C R T := by
  intro t ht
  by_cases ht0 : 0 ≤ t
  · exact forward_linear_growth_bound hC hT hG_lin hγ0
      (hγ_cont.mono (Icc_subset_Icc_left (by linarith)))
      (fun s hs => hγ_ode s ⟨by linarith [hs.1], hs.2⟩) t ⟨ht0, ht.2⟩
  · have hmt : MapsTo Neg.neg (Icc 0 T) (Icc (-T) T) :=
      fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hneg_ode : ∀ s ∈ Ioo 0 T, HasDerivAt (fun τ => γ (-τ)) ((-G) (γ (-s))) s := by
      intro s hs
      have hs' : -s ∈ Ioo (-T) T := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have hc := (hγ_ode (-s) hs').hasFDerivAt.comp_hasDerivAt s (hasDerivAt_neg s)
      exact hc.congr_deriv (by simp)
    have hbound_neg := forward_linear_growth_bound (G := -G) hC hT
      (fun y => by simpa using hG_lin y) (by simpa using hγ0)
      (hγ_cont.comp continuousOn_neg hmt) hneg_ode (-t) ⟨by linarith, by linarith [ht.1]⟩
    simpa using hbound_neg

/-- Smooth radial cutoff function equal to `1` on `closedBall 0 (M + 1)` and `0` outside `ball 0 (M + 2)`. -/
def radialCutoff (M : ℝ) (y : Vec3) : ℝ :=
  Real.smoothTransition ((M + 2) ^ 2 - ‖y‖ ^ 2)

/-- Globally bounded `C^1` cutoff vector field agreeing with `B` on `closedBall 0 (M + 1)`. -/
def cutoffField (B : Vec3 → Vec3) (M : ℝ) (y : Vec3) : Vec3 :=
  radialCutoff M y • B y

theorem radialCutoff_contDiff (M : ℝ) : ContDiff ℝ 1 (radialCutoff M) := by
  unfold radialCutoff
  exact Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))

theorem radialCutoff_nonneg (M : ℝ) (y : Vec3) : 0 ≤ radialCutoff M y :=
  Real.smoothTransition.nonneg _

theorem radialCutoff_le_one (M : ℝ) (y : Vec3) : radialCutoff M y ≤ 1 :=
  Real.smoothTransition.le_one _

theorem radialCutoff_eq_one {M : ℝ} (hM : 0 ≤ M) {y : Vec3} (hy : ‖y‖ ≤ M + 1) :
    radialCutoff M y = 1 := by
  unfold radialCutoff
  apply Real.smoothTransition.one_of_one_le
  have hsq : ‖y‖ ^ 2 ≤ (M + 1) ^ 2 := sq_le_sq' (by linarith [norm_nonneg y]) hy
  nlinarith

theorem radialCutoff_eq_zero {M : ℝ} (hM : 0 ≤ M) {y : Vec3} (hy : M + 2 ≤ ‖y‖) :
    radialCutoff M y = 0 := by
  unfold radialCutoff
  apply Real.smoothTransition.zero_of_nonpos
  have hsq : (M + 2) ^ 2 ≤ ‖y‖ ^ 2 := sq_le_sq' (by linarith) hy
  linarith

theorem cutoffField_contDiff {B : Vec3 → Vec3} (hB : ContDiff ℝ 1 B) (M : ℝ) :
    ContDiff ℝ 1 (cutoffField B M) :=
  (radialCutoff_contDiff M).smul hB

theorem cutoffField_eq_of_le {B : Vec3 → Vec3} {M : ℝ} (hM : 0 ≤ M) {y : Vec3} (hy : ‖y‖ ≤ M + 1) :
    cutoffField B M y = B y := by
  unfold cutoffField
  rw [radialCutoff_eq_one hM hy, one_smul]

theorem fderiv_cutoffField_eq_of_lt {B : Vec3 → Vec3} {M : ℝ} (hM : 0 ≤ M) {y : Vec3}
    (hy : ‖y‖ < M + 1) :
    fderiv ℝ (cutoffField B M) y = fderiv ℝ B y := by
  have hev : cutoffField B M =ᶠ[𝓝 y] B := by
    have hmem : ball (0 : Vec3) (M + 1) ∈ 𝓝 y :=
      isOpen_ball.mem_nhds (by simpa [mem_ball, dist_zero_right] using hy)
    filter_upwards [hmem] with z hz
    rw [mem_ball, dist_zero_right] at hz
    exact cutoffField_eq_of_le hM hz.le
  exact hev.fderiv_eq

theorem cutoffField_norm_le {B : Vec3 → Vec3} (M : ℝ) (y : Vec3) :
    ‖cutoffField B M y‖ ≤ ‖B y‖ := by
  unfold cutoffField
  rw [norm_smul, Real.norm_of_nonneg (radialCutoff_nonneg M y)]
  exact mul_le_of_le_one_left (norm_nonneg _) (radialCutoff_le_one M y)

theorem cutoffField_zero_of_gt {B : Vec3 → Vec3} {M : ℝ} (hM : 0 ≤ M) {y : Vec3}
    (hy : M + 2 < ‖y‖) :
    cutoffField B M y = 0 ∧ fderiv ℝ (cutoffField B M) y = 0 := by
  have h0 : cutoffField B M y = 0 := by
    unfold cutoffField
    rw [radialCutoff_eq_zero hM hy.le, zero_smul]
  refine ⟨h0, ?_⟩
  have hopen : IsOpen {z : Vec3 | M + 2 < ‖z‖} := isOpen_lt continuous_const continuous_norm
  have hev : cutoffField B M =ᶠ[𝓝 y] (fun _ => (0 : Vec3)) := by
    filter_upwards [hopen.mem_nhds hy] with z hz
    unfold cutoffField
    rw [radialCutoff_eq_zero hM hz.le, zero_smul]
  rw [hev.fderiv_eq]
  simp

/-- Global boundedness, global Lipschitz bound, and global uniform continuity of `fderiv`
for `cutoffField B M`. -/
theorem cutoffField_global_bounds {B : Vec3 → Vec3} (hB : ContDiff ℝ 1 B) {M : ℝ} (hM : 0 ≤ M) :
    ∃ (L K : ℝ≥0), (0 : ℝ) < K ∧
      (∀ y : Vec3, ‖cutoffField B M y‖ ≤ L) ∧
      (∀ y : Vec3, ‖fderiv ℝ (cutoffField B M) y‖ ≤ K) ∧
      LipschitzWith K (cutoffField B M) ∧
      UniformContinuous (fderiv ℝ (cutoffField B M)) := by
  set G := cutoffField B M
  have hG : ContDiff ℝ 1 G := cutoffField_contDiff hB M
  have hG_diff : Differentiable ℝ G := hG.differentiable one_ne_zero
  have hDG_cont : Continuous (fderiv ℝ G) := hG.continuous_fderiv one_ne_zero
  have hcomp_G : IsCompact ((fun y : Vec3 => ‖G y‖) '' closedBall (0 : Vec3) (M + 3)) :=
    (isCompact_closedBall (0 : Vec3) (M + 3)).image hG.continuous.norm
  have hcomp_DG : IsCompact ((fun y : Vec3 => ‖fderiv ℝ G y‖) '' closedBall (0 : Vec3) (M + 3)) :=
    (isCompact_closedBall (0 : Vec3) (M + 3)).image hDG_cont.norm
  rcases hcomp_G.bddAbove with ⟨L₀, hL₀⟩
  rcases hcomp_DG.bddAbove with ⟨K₀, hK₀⟩
  set L : ℝ≥0 := ⟨max 0 L₀, le_max_left _ _⟩
  set K : ℝ≥0 := ⟨max 0 K₀ + 1, by positivity⟩
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast (by positivity : 0 < max 0 K₀ + 1)
  have hL_bound : ∀ y : Vec3, ‖G y‖ ≤ L := by
    intro y
    by_cases hy : ‖y‖ ≤ M + 3
    · have hm := hL₀ ⟨y, by rwa [mem_closedBall, dist_zero_right], rfl⟩
      exact hm.trans (le_max_right 0 L₀)
    · have hz := (cutoffField_zero_of_gt (B := B) (y := y) hM (by linarith [lt_of_not_ge hy])).1
      change ‖cutoffField B M y‖ ≤ max 0 L₀
      rw [hz, norm_zero]
      exact le_max_left 0 L₀
  have hK_bound : ∀ y : Vec3, ‖fderiv ℝ G y‖ ≤ K := by
    intro y
    by_cases hy : ‖y‖ ≤ M + 3
    · have hm := hK₀ ⟨y, by rwa [mem_closedBall, dist_zero_right], rfl⟩
      change ‖fderiv ℝ G y‖ ≤ max 0 K₀ + 1
      linarith [le_max_right (0 : ℝ) K₀]
    · have hz := (cutoffField_zero_of_gt (B := B) (y := y) hM (by linarith [lt_of_not_ge hy])).2
      change ‖fderiv ℝ (cutoffField B M) y‖ ≤ max 0 K₀ + 1
      rw [hz, norm_zero]
      positivity
  have hLip : LipschitzWith K G :=
    lipschitzWith_of_nnnorm_fderiv_le hG_diff fun y => by
      rw [← NNReal.coe_le_coe]
      exact hK_bound y
  have hUC : UniformContinuous (fderiv ℝ G) := by
    rw [Metric.uniformContinuous_iff]
    intro ε hε
    have huc_ball : UniformContinuousOn (fderiv ℝ G) (closedBall (0 : Vec3) (M + 4)) :=
      (isCompact_closedBall (0 : Vec3) (M + 4)).uniformContinuousOn_of_continuous hDG_cont.continuousOn
    rcases Metric.uniformContinuousOn_iff.mp huc_ball ε hε with ⟨δ, hδ_pos, hδ⟩
    refine ⟨min δ 1, lt_min hδ_pos one_pos, fun p q hpq => ?_⟩
    by_cases hp : ‖p‖ ≤ M + 3
    · have hq : ‖q‖ ≤ M + 4 := by
        have htri := norm_le_insert' q p
        rw [dist_eq_norm, norm_sub_rev] at hpq
        linarith [lt_of_lt_of_le hpq (min_le_right δ 1)]
      exact hδ p (by rw [mem_closedBall, dist_zero_right]; linarith)
        q (by rw [mem_closedBall, dist_zero_right]; linarith)
        (lt_of_lt_of_le hpq (min_le_left δ 1))
    · by_cases hq : ‖q‖ ≤ M + 3
      · have hp' : ‖p‖ ≤ M + 4 := by
          have htri := norm_le_insert' p q
          rw [dist_eq_norm] at hpq
          linarith [lt_of_lt_of_le hpq (min_le_right δ 1)]
        exact hδ p (by rw [mem_closedBall, dist_zero_right]; linarith)
          q (by rw [mem_closedBall, dist_zero_right]; linarith)
          (lt_of_lt_of_le hpq (min_le_left δ 1))
      · have hpz := (cutoffField_zero_of_gt (B := B) (y := p) hM (by linarith [lt_of_not_ge hp])).2
        have hqz := (cutoffField_zero_of_gt (B := B) (y := q) hM (by linarith [lt_of_not_ge hq])).2
        change dist (fderiv ℝ (cutoffField B M) p) (fderiv ℝ (cutoffField B M) q) < ε
        rw [hpz, hqz, dist_self]
        exact hε
  exact ⟨L, K, hK_pos, hL_bound, hK_bound, hLip, hUC⟩

end FlowCutoff
end
