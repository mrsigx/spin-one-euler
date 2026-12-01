import C1EulerLiouville.Defs
import C1EulerLiouville.AnalyticBridge
import C1EulerLiouville.BridgeLemmas
import C1EulerLiouville.AlgebraAndSuite7
import C1EulerLiouville.Confinement
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open scoped InnerProductSpace Matrix NNReal ENNReal

noncomputable section

/-! ### Smoothness Helpers for `drift` and `driftHead` -/

theorem contDiff_drift (b : ℝ) {V : Vec3 → Vec3} (hV : ContDiff ℝ 1 V) :
    ContDiff ℝ 1 (drift b V) := by
  have heq : drift b V = (fun x : Vec3 => b • x) + V := by ext x i; simp [drift]
  rw [heq]
  exact (contDiff_id.const_smul b).add hV

theorem differentiable_driftHead (a b : ℝ) {V : Vec3 → Vec3} {P : Vec3 → ℝ}
    (hV : ContDiff ℝ 1 V) (hP : ContDiff ℝ 1 P) :
    Differentiable ℝ (driftHead a b V P) := by
  intro x
  have hB : DifferentiableAt ℝ (drift b V) x :=
    (contDiff_drift b hV).differentiable one_ne_zero x
  have h1 : DifferentiableAt ℝ (fun y : Vec3 => (1 / 2 : ℝ) * ‖drift b V y‖ ^ 2) x := by
    have heq : (fun y : Vec3 => (1 / 2 : ℝ) * ‖drift b V y‖ ^ 2) =
        (fun y : Vec3 => (1 / 2 : ℝ) * ⟪drift b V y, drift b V y⟫_ℝ) := by
      ext y; rw [real_inner_self_eq_norm_sq]
    rw [heq]
    exact (hB.inner ℝ hB).const_mul (1 / 2 : ℝ)
  have h2 : DifferentiableAt ℝ P x := hP.differentiable one_ne_zero x
  have h3 : DifferentiableAt ℝ (fun y : Vec3 => (a * b / 2) * ‖y‖ ^ 2) x := by
    have heq : (fun y : Vec3 => (a * b / 2) * ‖y‖ ^ 2) =
        (fun y : Vec3 => (a * b / 2) * ⟪y, y⟫_ℝ) := by
      ext y; rw [real_inner_self_eq_norm_sq]
    rw [heq]
    exact (differentiableAt_id.inner ℝ differentiableAt_id).const_mul (a * b / 2)
  have heq : driftHead a b V P =
      (fun y => (1 / 2 : ℝ) * ‖drift b V y‖ ^ 2 + P y - (a * b / 2) * ‖y‖ ^ 2) := by
    ext y; unfold driftHead modifiedPressure; ring
  rw [heq]
  exact (h1.add h2).sub h3

theorem continuous_driftHead (a b : ℝ) {V : Vec3 → Vec3} {P : Vec3 → ℝ}
    (hV : ContDiff ℝ 1 V) (hP : ContDiff ℝ 1 P) :
    Continuous (driftHead a b V P) :=
  (differentiable_driftHead a b hV hP).continuous

/-! ### Frozen Export 26: Lemma 6 (`drift_head_monotone_and_limit_eq`) -/

theorem drift_head_monotone_and_limit_eq {a b : ℝ} (hb : 0 < b) (hab : b < a)
    {V : Vec3 → Vec3} {P : Vec3 → ℝ} (hsol : ProfileSolution a b V P) (hsub : Sublinear V)
    (flow : CompleteC1Flow (drift b V)) (x : Vec3) :
    ∃ L : ℝ,
      Monotone (fun t => driftHead a b V P (backwardOrbit flow x t)) ∧
      (∀ t : ℝ, 0 ≤ t → HasDerivAt (fun s => driftHead a b V P (backwardOrbit flow x s))
        ((a - b) * ‖drift b V (backwardOrbit flow x t)‖ ^ 2) t) ∧
      Filter.Tendsto (fun t => driftHead a b V P (backwardOrbit flow x t)) Filter.atTop (nhds L) ∧
      Filter.Tendsto (fun t => drift b V (backwardOrbit flow x t)) Filter.atTop (nhds 0) ∧
      ∀ y ∈ backwardOmegaLimitSet flow x, drift b V y = 0 ∧ driftHead a b V P y = L := by
  rcases hsol with ⟨hV, hP, _, hmom⟩
  let B : Vec3 → Vec3 := drift b V
  let h : Vec3 → ℝ := driftHead a b V P
  let z : ℝ → Vec3 := backwardOrbit flow x
  let f : ℝ → ℝ := fun t => h (z t)
  let g : ℝ → ℝ := fun t => ‖B (z t)‖ ^ 2
  have hB_cd : ContDiff ℝ 1 B := contDiff_drift b hV
  have hh_diff : Differentiable ℝ h := differentiable_driftHead a b hV hP
  have hh_cont : Continuous h := hh_diff.continuous
  have hz_cont : Continuous z := continuous_backwardOrbit flow x
  -- 1. Derivative of f(t) = h(z(t)) for all t : ℝ
  have hf_deriv : ∀ t : ℝ, HasDerivAt f ((a - b) * g t) t := by
    intro t
    have hz_d := hasDerivAt_backwardOrbit flow x t
    have hh_d := (hh_diff (z t)).hasFDerivAt
    have hcomp := hh_d.comp_hasDerivAt t hz_d
    refine hcomp.congr_deriv ?_
    have hgrad_id := (drift_head_gradient_identity
      (hV.differentiable one_ne_zero (z t))
      (hP.differentiable one_ne_zero (z t))
      (hmom (z t))).2
    rw [map_neg, ← inner_grad3 h (z t) (B (z t)), real_inner_comm]
    dsimp [h, B, g] at hgrad_id ⊢
    linarith
  -- 2. Monotonicity of f
  have hf_mono : Monotone f := by
    refine monotone_of_deriv_nonneg (fun t => (hf_deriv t).differentiableAt) ?_
    intro t
    rw [(hf_deriv t).deriv]
    have hd_pos : 0 < a - b := by linarith
    exact mul_nonneg hd_pos.le (sq_nonneg _)
  -- 3. Boundedness above on R₀ confinement ball -> finite limit L
  rcases backward_confinement_and_omega_limit hb hV hsub flow with ⟨R₀, _, h_all⟩
  rcases h_all x with ⟨⟨T, hT_nn, hT_ball⟩, _, _, _, _⟩
  have hcomp_h : IsCompact (h '' Metric.closedBall (0 : Vec3) R₀) :=
    (isCompact_closedBall (0 : Vec3) R₀).image hh_cont
  have h_bdd_f : BddAbove (Set.range f) := by
    rcases hcomp_h.bddAbove with ⟨M_h, hM_h⟩
    refine ⟨M_h, ?_⟩
    rintro _ ⟨t, rfl⟩
    have ht_max : t ≤ max t T := le_max_left t T
    have hT_max : T ≤ max t T := le_max_right t T
    have hf_le : f t ≤ f (max t T) := hf_mono ht_max
    have hmem : h (z (max t T)) ∈ h '' Metric.closedBall (0 : Vec3) R₀ :=
      ⟨z (max t T), hT_ball (max t T) hT_max, rfl⟩
    exact hf_le.trans (hM_h hmem)
  set L : ℝ := iSup f
  have hf_lim : Filter.Tendsto f Filter.atTop (nhds L) :=
    tendsto_atTop_ciSup hf_mono h_bdd_f
  -- 4. Barbalat's lemma via MVT on g(t) = ‖B(z(t))‖² and f(t)
  have hcomp_B : IsCompact ((fun y : Vec3 => ‖B y‖) '' Metric.closedBall (0 : Vec3) R₀) :=
    (isCompact_closedBall (0 : Vec3) R₀).image hB_cd.continuous.norm
  have hcomp_DB : IsCompact ((fun y : Vec3 => ‖fderiv ℝ B y‖) '' Metric.closedBall (0 : Vec3) R₀) :=
    (isCompact_closedBall (0 : Vec3) R₀).image (hB_cd.continuous_fderiv one_ne_zero).norm
  rcases hcomp_B.bddAbove with ⟨M_B, hM_B⟩
  rcases hcomp_DB.bddAbove with ⟨M_DB, hM_DB⟩
  set K_lip : ℝ := 2 * |M_DB| * (|M_B| + 1) ^ 2 + 1
  have hK_pos : 0 < K_lip := by positivity
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (2 * ⟪B (z t), (fderiv ℝ B (z t)) (-B (z t))⟫_ℝ) t := by
    intro t
    have hBz : HasDerivAt (fun s => B (z s)) ((fderiv ℝ B (z t)) (-B (z t))) t :=
      ((hB_cd.differentiable one_ne_zero (z t)).hasFDerivAt).comp_hasDerivAt t
        (hasDerivAt_backwardOrbit flow x t)
    exact hasDerivAt_norm_sq_comp hBz
  have hg_deriv_bound : ∀ t : ℝ, T ≤ t → |2 * ⟪B (z t), (fderiv ℝ B (z t)) (-B (z t))⟫_ℝ| ≤ K_lip := by
    intro t ht
    have hzb : z t ∈ Metric.closedBall (0 : Vec3) R₀ := hT_ball t ht
    have hb1 : ‖B (z t)‖ ≤ |M_B| + 1 := by
      have hm : ‖B (z t)‖ ≤ M_B := hM_B ⟨z t, hzb, rfl⟩
      linarith [le_abs_self M_B]
    have hb2 : ‖fderiv ℝ B (z t)‖ ≤ |M_DB| :=
      (hM_DB ⟨z t, hzb, rfl⟩).trans (le_abs_self M_DB)
    have hcs : |⟪B (z t), (fderiv ℝ B (z t)) (-B (z t))⟫_ℝ| ≤ ‖B (z t)‖ * (‖fderiv ℝ B (z t)‖ * ‖B (z t)‖) := by
      have h_in := abs_real_inner_le_norm (B (z t)) ((fderiv ℝ B (z t)) (-B (z t)))
      have h_op : ‖(fderiv ℝ B (z t)) (-B (z t))‖ ≤ ‖fderiv ℝ B (z t)‖ * ‖B (z t)‖ := by
        simpa [norm_neg] using (fderiv ℝ B (z t)).le_opNorm (-B (z t))
      exact h_in.trans (mul_le_mul_of_nonneg_left h_op (norm_nonneg _))
    have hprod : ‖B (z t)‖ * (‖fderiv ℝ B (z t)‖ * ‖B (z t)‖) ≤ |M_DB| * (|M_B| + 1) ^ 2 := by
      have h1 : ‖fderiv ℝ B (z t)‖ * ‖B (z t)‖ ≤ |M_DB| * (|M_B| + 1) :=
        mul_le_mul hb2 hb1 (norm_nonneg _) (abs_nonneg _)
      have h2 : ‖B (z t)‖ * (‖fderiv ℝ B (z t)‖ * ‖B (z t)‖) ≤ (|M_B| + 1) * (|M_DB| * (|M_B| + 1)) :=
        mul_le_mul hb1 h1 (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
      linarith [show (|M_B| + 1) * (|M_DB| * (|M_B| + 1)) = |M_DB| * (|M_B| + 1) ^ 2 by ring]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    dsimp [K_lip]
    linarith
  have hg_lim : Filter.Tendsto g Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    by_contra! hnot
    set δ : ℝ := ε / (2 * K_lip)
    have hδ_pos : 0 < δ := div_pos hε (by positivity)
    have hd_pos : 0 < a - b := by linarith
    set η : ℝ := δ * (a - b) * (ε / 2)
    have hη_pos : 0 < η := by positivity
    rw [Metric.tendsto_atTop] at hf_lim
    rcases hf_lim (η / 3) (by positivity) with ⟨N_f, hN_f⟩
    rcases hnot (max N_f T) with ⟨t₁, ht₁_max, ht₁_ge⟩
    have ht₁_Nf : N_f ≤ t₁ := le_trans (le_max_left N_f T) ht₁_max
    have ht₁_T : T ≤ t₁ := le_trans (le_max_right N_f T) ht₁_max
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at ht₁_ge
    have hg_stay : ∀ s ∈ Set.Ioo t₁ (t₁ + δ), ε / 2 ≤ g s := by
      intro s hs
      have hg_cont : Continuous g := (hB_cd.continuous.comp hz_cont).norm.pow 2
      rcases exists_hasDerivAt_eq_slope g
        (fun u => 2 * ⟪B (z u), (fderiv ℝ B (z u)) (-B (z u))⟫_ℝ)
        hs.1 hg_cont.continuousOn (fun u _ => hg_deriv u) with ⟨c, hc_mem, hc_eq⟩
      have hc_T : T ≤ c := le_trans ht₁_T hc_mem.1.le
      have hc_bnd := hg_deriv_bound c hc_T
      have hs_pos : 0 < s - t₁ := sub_pos.mpr hs.1
      have hdiff_abs : |g s - g t₁| ≤ K_lip * (s - t₁) := by
        have hdiv : |(g s - g t₁) / (s - t₁)| ≤ K_lip := by
          rw [← hc_eq]; exact hc_bnd
        rw [abs_div, abs_of_pos hs_pos, div_le_iff₀ hs_pos] at hdiv
        exact hdiv
      have hstep_le : K_lip * (s - t₁) ≤ ε / 2 := by
        have hs_lt : s - t₁ ≤ δ := by linarith [hs.2]
        have hm := mul_le_mul_of_nonneg_left hs_lt hK_pos.le
        have hkd : K_lip * δ = ε / 2 := by
          dsimp [δ]
          field_simp [hK_pos.ne']
        linarith
      have hlow : g t₁ - |g s - g t₁| ≤ g s := by
        have := neg_abs_le (g s - g t₁)
        linarith
      linarith
    have hf_cont : Continuous f := hh_cont.comp hz_cont
    rcases exists_hasDerivAt_eq_slope f (fun u => (a - b) * g u)
      (by linarith : t₁ < t₁ + δ) hf_cont.continuousOn (fun u _ => hf_deriv u) with ⟨c, hc_mem, hc_eq⟩
    have hgc : ε / 2 ≤ g c := hg_stay c hc_mem
    have hf_inc : η ≤ f (t₁ + δ) - f t₁ := by
      have hsub : (t₁ + δ) - t₁ = δ := by ring
      rw [hsub] at hc_eq
      have heq_f : f (t₁ + δ) - f t₁ = (a - b) * g c * δ :=
        ((eq_div_iff hδ_pos.ne').mp hc_eq).symm
      rw [heq_f]
      dsimp [η]
      have hm1 : (a - b) * (ε / 2) ≤ (a - b) * g c :=
        mul_le_mul_of_nonneg_left hgc hd_pos.le
      have hm2 := mul_le_mul_of_nonneg_right hm1 hδ_pos.le
      linarith
    have hd1 := hN_f t₁ ht₁_Nf
    have hd2 := hN_f (t₁ + δ) (by linarith)
    rw [Real.dist_eq] at hd1 hd2
    have h1 := abs_lt.mp hd1
    have h2 := abs_lt.mp hd2
    linarith
  have hB_lim : Filter.Tendsto (fun t => B (z t)) Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hg_lim
    have heq_fn : ((fun u : ℝ => √u) ∘ g) = (fun t => ‖B (z t)‖) := by
      ext t
      exact Real.sqrt_sq (norm_nonneg _)
    rw [Real.sqrt_zero, heq_fn] at hsqrt
    exact hsqrt
  -- 5. On backwardOmegaLimitSet: B y = 0 and h y = L
  have hK_eq : ∀ y ∈ backwardOmegaLimitSet flow x, B y = 0 ∧ h y = L := by
    intro y hy
    rw [backwardOmegaLimitSet, Set.mem_iInter] at hy
    have hBy_zero : ‖B y‖ = 0 := by
      apply le_antisymm _ (norm_nonneg _)
      by_contra! hpos
      have h_evB := (tendsto_zero_iff_norm_tendsto_zero.mp hB_lim)
      rw [Metric.tendsto_atTop] at h_evB
      rcases h_evB (‖B y‖ / 2) (half_pos hpos) with ⟨N_r, hN_r⟩
      set N : ℕ := Nat.ceil (max 0 N_r)
      have hNr_le : N_r ≤ (N : ℝ) := le_trans (le_max_right 0 N_r) (Nat.le_ceil _)
      set S_cl : Set Vec3 := {q : Vec3 | ‖B q‖ ≤ ‖B y‖ / 2}
      have hS_closed : IsClosed S_cl := isClosed_le hB_cd.continuous.norm continuous_const
      have hsub : z '' Set.Ici (N : ℝ) ⊆ S_cl := by
        rintro _ ⟨t, ht : (N : ℝ) ≤ t, rfl⟩
        have hd := hN_r t (le_trans hNr_le ht)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hd
        exact hd.le
      have hyS : y ∈ S_cl := (closure_minimal hsub hS_closed) (hy N)
      have : ‖B y‖ ≤ ‖B y‖ / 2 := hyS
      linarith
    have hhy_eq : |h y - L| = 0 := by
      apply le_antisymm _ (abs_nonneg _)
      by_contra! hpos
      have h_evh := hf_lim
      rw [Metric.tendsto_atTop] at h_evh
      rcases h_evh (|h y - L| / 2) (half_pos hpos) with ⟨N_r, hN_r⟩
      set N : ℕ := Nat.ceil (max 0 N_r)
      have hNr_le : N_r ≤ (N : ℝ) := le_trans (le_max_right 0 N_r) (Nat.le_ceil _)
      set S_cl : Set Vec3 := {q : Vec3 | |h q - L| ≤ |h y - L| / 2}
      have hS_closed : IsClosed S_cl :=
        isClosed_le (hh_cont.sub continuous_const).abs continuous_const
      have hsub : z '' Set.Ici (N : ℝ) ⊆ S_cl := by
        rintro _ ⟨t, ht : (N : ℝ) ≤ t, rfl⟩
        have hd := hN_r t (le_trans hNr_le ht)
        rw [Real.dist_eq] at hd
        exact hd.le
      have hyS : y ∈ S_cl := (closure_minimal hsub hS_closed) (hy N)
      have : |h y - L| ≤ |h y - L| / 2 := hyS
      linarith
    exact ⟨norm_eq_zero.mp hBy_zero, sub_eq_zero.mp (abs_eq_zero.mp hhy_eq)⟩
  exact ⟨L, hf_mono, fun t _ => hf_deriv t, hf_lim, hB_lim, hK_eq⟩

end
