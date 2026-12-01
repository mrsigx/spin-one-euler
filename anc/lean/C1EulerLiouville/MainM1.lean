import C1EulerLiouville.Defs
import C1EulerLiouville.AnalyticBridge
import C1EulerLiouville.BridgeLemmas
import C1EulerLiouville.AlgebraAndSuite7
import C1EulerLiouville.Confinement
import C1EulerLiouville.DriftHead
import C1EulerLiouville.Spectrum
import C1EulerLiouville.NullBasin
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open scoped InnerProductSpace Matrix NNReal ENNReal

noncomputable section

/-! ### Frozen Export 32: Theorem 1 at M1 (`euler_c1_liouville_m1`) -/

theorem euler_c1_liouville_m1 {a b : ℝ} (hb : 0 < b) (hab : b < a)
    {V : Vec3 → Vec3} {P : Vec3 → ℝ} (hsol : ProfileSolution a b V P) (hsub : Sublinear V)
    (bridge : PaperAnalyticBridge a b V P) (hm2 : M2PendingHypotheses b V bridge.flow) :
    (∃ (v : Vec3) (C : ℝ), ∀ x : Vec3, V x = v ∧ P x = -a * ⟪v, x⟫_ℝ + C) ∧
    (Filter.Tendsto V radialAtTop (nhds 0) → ∀ x : Vec3, V x = 0) ∧
    ((∃ p : ℝ, 0 < p ∧ InLorentzWeak p V) → ∀ x : Vec3, V x = 0) := by
  have hcurl : ∀ y : Vec3, curl3 V y = 0 :=
    (bad_basin_measure_zero_and_curl_zero hb hab hsol hsub bridge.flow bridge.cauchyWeber hm2).2
  rcases hsol with ⟨hV, hP, hdiv, hmom⟩
  -- Step 1: fderiv ℝ V x = 0 for all x via HarmonicGradientBound + Sublinear V
  have hfderiv_zero : ∀ x : Vec3, fderiv ℝ V x = 0 := by
    intro x
    have hnorm_zero : ‖fderiv ℝ V x‖ = 0 := by
      apply le_antisymm _ (norm_nonneg _)
      by_contra! hpos
      set ε : ℝ := ‖fderiv ℝ V x‖ / 2
      have hε_pos : 0 < ε := half_pos hpos
      rcases (sublinear_iff_forall_eps.mp hsub) (ε / 6) (by positivity) with ⟨R₁, hR₁_pos, hR₁⟩
      have hcomp_V : IsCompact ((fun y : Vec3 => ‖V y‖) '' Metric.closedBall (0 : Vec3) R₁) :=
        (isCompact_closedBall (0 : Vec3) R₁).image hV.continuous.norm
      rcases hcomp_V.bddAbove with ⟨M₁, hM₁⟩
      set M₁' : ℝ := max 0 M₁ + 1
      have hM₁'_pos : 0 < M₁' := by positivity
      set R : ℝ := max (R₁ + ‖x‖ + 1) ((6 * M₁') / ε)
      have hR_pos : 0 < R :=
        lt_of_lt_of_le (by positivity : 0 < R₁ + ‖x‖ + 1) (le_max_left _ _)
      have hx_lt_R : ‖x‖ < R := by
        have hle := le_max_left (R₁ + ‖x‖ + 1) ((6 * M₁') / ε)
        linarith
      set M_R : ℝ := (ε / 3) * R
      have hV_on_ball : ∀ y ∈ Metric.closedBall x R, ‖V y‖ ≤ M_R := by
        intro y hy
        rw [Metric.mem_closedBall, dist_eq_norm] at hy
        by_cases hyR1 : ‖y‖ ≤ R₁
        · have hy_mem : y ∈ Metric.closedBall (0 : Vec3) R₁ := by
            rwa [Metric.mem_closedBall, dist_zero_right]
          have h1 : ‖V y‖ ≤ M₁' := by
            have hm := hM₁ ⟨y, hy_mem, rfl⟩
            dsimp [M₁']; linarith [le_max_right (0 : ℝ) M₁]
          have h2 : M₁' ≤ (ε / 6) * R := by
            have hR_ge : (6 * M₁') / ε ≤ R := le_max_right _ _
            have hm := (div_le_iff₀ hε_pos).mp hR_ge
            linarith
          dsimp [M_R]
          linarith [mul_pos hε_pos hR_pos]
        · have hy_ge : R₁ ≤ ‖y‖ := le_of_not_ge hyR1
          have hy_norm : ‖y‖ ≤ ‖x‖ + R := by
            have htri := norm_le_insert' y x
            linarith
          have hVy := hR₁ y hy_ge
          have h_step : (ε / 6) * ‖y‖ ≤ (ε / 6) * (2 * R) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          dsimp [M_R]
          linarith
      have hop := bridge.harmonicBound.opNorm_bound hV hdiv hcurl x R M_R hR_pos hV_on_ball
      have hrhs : (3 / R) * M_R = ε := by
        dsimp [M_R]
        field_simp [hR_pos.ne']
      rw [hrhs] at hop
      dsimp [ε] at hop
      linarith
    exact norm_eq_zero.mp hnorm_zero
  -- Step 2: V is constant v := V 0, and P x = -a * ⟪v, x⟫_ℝ + C
  set v : Vec3 := V 0
  have hV_const : ∀ x : Vec3, V x = v := fun x =>
    is_const_of_fderiv_eq_zero (hV.differentiable one_ne_zero) hfderiv_zero x 0
  let g_P : Vec3 → ℝ := fun y => P y + a * ⟪v, y⟫_ℝ
  have hgP_diff : Differentiable ℝ g_P := by
    intro y
    have h1 := hP.differentiable one_ne_zero y
    have h2 := ((InnerProductSpace.toDual ℝ Vec3 v).differentiableAt (x := y)).const_mul a
    exact h1.add h2
  have hgP_fderiv : ∀ y : Vec3, fderiv ℝ g_P y = 0 := by
    intro y
    have h1 : HasFDerivAt P (fderiv ℝ P y) y := (hP.differentiable one_ne_zero y).hasFDerivAt
    have h2 : HasFDerivAt (fun z => a * ⟪v, z⟫_ℝ) (a • InnerProductSpace.toDual ℝ Vec3 v) y :=
      ((InnerProductSpace.toDual ℝ Vec3 v).hasFDerivAt (x := y)).const_mul a
    have hsum := h1.add h2
    change fderiv ℝ (P + fun z => a * ⟪v, z⟫_ℝ) y = 0
    rw [hsum.fderiv]
    ext w
    simp only [add_apply, smul_apply, InnerProductSpace.toDual_apply_apply,
      zero_apply, smul_eq_mul, ← inner_grad3 P y w]
    have hm := hmom y
    unfold momRes at hm
    rw [hV_const y, hfderiv_zero y, zero_apply, add_zero] at hm
    have hgradP : grad3 P y = -(a • v) := eq_neg_of_add_eq_zero_right hm
    rw [hgradP, inner_neg_left, real_inner_smul_left]
    ring
  set C : ℝ := g_P 0
  have hP_aff : ∀ x : Vec3, P x = -a * ⟪v, x⟫_ℝ + C := by
    intro x
    have hc : g_P x = C := is_const_of_fderiv_eq_zero hgP_diff hgP_fderiv x 0
    dsimp [g_P] at hc
    linarith
  refine ⟨⟨v, C, fun x => ⟨hV_const x, hP_aff x⟩⟩, ?_, ?_⟩
  -- Step 3: Tendsto V radialAtTop (nhds 0) → V = 0
  · intro h_tend x
    have he1_norm : ‖e1‖ = 1 := by simp [e1, basisVec]
    have h_seq_rad : Filter.Tendsto (fun n : ℕ => (n : ℝ) • e1) Filter.atTop radialAtTop := by
      unfold radialAtTop
      rw [Filter.tendsto_comap_iff]
      have heq_n : ((fun y : Vec3 => ‖y‖) ∘ fun n : ℕ => (n : ℝ) • e1) = fun n : ℕ => (n : ℝ) := by
        ext n
        simp [norm_smul, he1_norm]
      rw [heq_n]
      exact tendsto_natCast_atTop_atTop
    have h_to_0 : Filter.Tendsto (fun n : ℕ => V ((n : ℝ) • e1)) Filter.atTop (nhds 0) :=
      h_tend.comp h_seq_rad
    have h_to_v : Filter.Tendsto (fun n : ℕ => V ((n : ℝ) • e1)) Filter.atTop (nhds v) := by
      have heq_c : (fun n : ℕ => V ((n : ℝ) • e1)) = fun _ => v := funext fun _ => hV_const _
      rw [heq_c]
      exact tendsto_const_nhds
    have hv0 : v = 0 := tendsto_nhds_unique h_to_v h_to_0
    rw [hV_const x, hv0]
  -- Step 4: InLorentzWeak p V (p > 0) → V = 0
  · rintro ⟨p, hp_pos, C_w, _, hw⟩ x
    let _ := hp_pos
    by_cases hv : v = 0
    · rw [hV_const x, hv]
    · exfalso
      have hv_pos : 0 < ‖v‖ / 2 := half_pos (norm_pos_iff.mpr hv)
      have huniv : {y : Vec3 | ‖v‖ / 2 < ‖V y‖} = Set.univ := by
        ext y
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, hV_const y]
        linarith
      have htop := hw (‖v‖ / 2) hv_pos
      rw [huniv, MeasureTheory.measure_univ_of_isAddLeftInvariant] at htop
      exact (ENNReal.ofReal_lt_top).not_ge htop

/-! ### Frozen Export 33: Corollary 2 at M1 (`spin1_tail_exclusion_m1`) -/

private lemma norm_cross3_e3_le (x : Vec3) : ‖cross3 e3 x‖ ≤ ‖x‖ := by
  have hsq : ‖cross3 e3 x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
      Fin.sum_univ_three]
    have hc0 : (cross3 e3 x).ofLp 0 = -x.ofLp 1 := by
      change (crossProduct (toFun3 e3) (toFun3 x)) 0 = -x.ofLp 1
      simp [crossProduct, toFun3]
    have hc1 : (cross3 e3 x).ofLp 1 = x.ofLp 0 := by
      change (crossProduct (toFun3 e3) (toFun3 x)) 1 = x.ofLp 0
      simp [crossProduct, toFun3]
    have hc2 : (cross3 e3 x).ofLp 2 = 0 := by
      change (crossProduct (toFun3 e3) (toFun3 x)) 2 = 0
      simp [crossProduct, toFun3]
    rw [hc0, hc1, hc2]
    nlinarith [sq_nonneg (x.ofLp 2)]
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg x)).2

private lemma norm_spinOneLeading_le {x : Vec3} (hx : 0 < ‖x‖) :
    ‖SpinOneLeading x‖ ≤ ‖x‖ ^ (-(5 : ℝ) / 4) := by
  unfold SpinOneLeading
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hx.le _)]
  have hc := norm_cross3_e3_le x
  have hm := mul_le_mul_of_nonneg_left hc (Real.rpow_nonneg hx.le (-(9 : ℝ) / 4))
  have hrpow : ‖x‖ ^ (-(9 : ℝ) / 4) * ‖x‖ = ‖x‖ ^ (-(5 : ℝ) / 4) := by
    rw [← Real.rpow_add_one hx.ne' (-(9 : ℝ) / 4)]
    congr 1; ring
  rwa [hrpow] at hm

theorem spin1_tail_exclusion_m1 {V : Vec3 → Vec3} {P : Vec3 → ℝ}
    (hsol : ProfileSolution (5 / 9 : ℝ) (4 / 9 : ℝ) V P) (htail : HasSpinOneTail V)
    (bridge : PaperAnalyticBridge (5 / 9 : ℝ) (4 / 9 : ℝ) V P)
    (hm2 : M2PendingHypotheses (4 / 9 : ℝ) V bridge.flow) : False := by
  unfold HasSpinOneTail at htail
  have hev := (Asymptotics.isLittleO_iff.mp htail) (by norm_num : (0 : ℝ) < 1 / 2)
  rw [radialAtTop, Filter.Eventually, Filter.mem_comap] at hev
  rcases hev with ⟨S, hS, hS_sub⟩
  rw [Filter.mem_atTop_sets] at hS
  rcases hS with ⟨R₀, hR₀⟩
  set R₁ : ℝ := max R₀ 1
  have hR₁_ge1 : 1 ≤ R₁ := le_max_right R₀ 1
  have h_tail_half : ∀ x : Vec3, R₁ ≤ ‖x‖ →
      ‖V x - SpinOneLeading x‖ ≤ (1 / 2) * ‖x‖ ^ (-(5 : ℝ) / 4) := by
    intro x hx
    have hxS : ‖x‖ ∈ S := hR₀ ‖x‖ (le_trans (le_max_left R₀ 1) hx)
    have hle : ‖V x - SpinOneLeading x‖ ≤ (1 / 2) * ‖‖x‖ ^ (-(5 : ℝ) / 4)‖ := hS_sub hxS
    have hpos : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one (le_trans hR₁_ge1 hx)
    rwa [Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)] at hle
  have h_V_decay_bound : ∀ x : Vec3, R₁ ≤ ‖x‖ → ‖V x‖ ≤ (3 / 2) * ‖x‖ ^ (-(5 : ℝ) / 4) := by
    intro x hx
    have hpos : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one (le_trans hR₁_ge1 hx)
    have h1 := h_tail_half x hx
    have h2 := norm_spinOneLeading_le hpos
    have htri := norm_le_insert' (V x) (SpinOneLeading x)
    linarith
  -- Deduce Sublinear V and Tendsto V radialAtTop (nhds 0)
  have h_rpow_lim : Filter.Tendsto (fun r : ℝ => r ^ (-(5 : ℝ) / 4)) Filter.atTop (nhds 0) := by
    have heq_exp : (-(5 : ℝ) / 4) = -((5 : ℝ) / 4) := by ring
    simp_rw [heq_exp]
    exact tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5 / 4)
  have h_tend0 : Filter.Tendsto V radialAtTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
    intro ε hε
    have hev_r := (Metric.tendsto_atTop.mp (by simpa using h_rpow_lim.const_mul (3 / 2 : ℝ))) ε hε
    rcases hev_r with ⟨R₂, hR₂⟩
    rw [radialAtTop, Filter.Eventually, Filter.mem_comap]
    refine ⟨Set.Ici (max R₁ R₂), Filter.Ici_mem_atTop _, fun x hx => ?_⟩
    have hx1 : R₁ ≤ ‖x‖ := le_trans (le_max_left R₁ R₂) hx
    have hx2 : R₂ ≤ ‖x‖ := le_trans (le_max_right R₁ R₂) hx
    have hpos : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one (le_trans hR₁_ge1 hx1)
    have hd := hR₂ ‖x‖ hx2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
    show dist ‖V x‖ 0 < ε
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    exact (h_V_decay_bound x hx1).trans_lt hd
  have hsub : Sublinear V := by
    rw [sublinear_iff_forall_eps]
    intro ε hε
    have hev_r := (Metric.tendsto_atTop.mp (by simpa using h_rpow_lim.const_mul (3 / 2 : ℝ))) ε hε
    rcases hev_r with ⟨R₂, hR₂⟩
    refine ⟨max R₁ R₂, lt_of_lt_of_le zero_lt_one (le_trans hR₁_ge1 (le_max_left R₁ R₂)), fun x hx => ?_⟩
    have hx1 : R₁ ≤ ‖x‖ := le_trans (le_max_left R₁ R₂) hx
    have hx2 : R₂ ≤ ‖x‖ := le_trans (le_max_right R₁ R₂) hx
    have hx_ge1 : 1 ≤ ‖x‖ := le_trans hR₁_ge1 hx1
    have hd := hR₂ ‖x‖ hx2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
    calc
      ‖V x‖ ≤ (3 / 2) * ‖x‖ ^ (-(5 : ℝ) / 4) := h_V_decay_bound x hx1
      _ ≤ ε := hd.le
      _ = ε * 1 := (mul_one ε).symm
      _ ≤ ε * ‖x‖ := mul_le_mul_of_nonneg_left hx_ge1 hε.le
  -- Theorem 1 forces V = 0
  have hV_zero : ∀ x : Vec3, V x = 0 :=
    (euler_c1_liouville_m1 (by norm_num) (by norm_num) hsol hsub bridge hm2).2.1 h_tend0
  -- Evaluate at x_* := R₁ • e1 to contradict HasSpinOneTail
  set x_star : Vec3 := R₁ • e1
  have hR₁_pos : 0 < R₁ := lt_of_lt_of_le zero_lt_one hR₁_ge1
  have he1_norm : ‖e1‖ = 1 := by simp [e1, basisVec]
  have hx_norm : ‖x_star‖ = R₁ := by
    dsimp [x_star]
    rw [norm_smul, Real.norm_of_nonneg hR₁_pos.le, he1_norm, mul_one]
  have h_cross_star : cross3 e3 x_star = R₁ • e2 := by
    ext i
    have he1_i : ∀ j : Fin 3, e1.ofLp j = if j = 0 then 1 else 0 := fun j => by
      fin_cases j <;> simp [e1, basisVec, stdBasis]
    have he2_i : ∀ j : Fin 3, e2.ofLp j = if j = 1 then 1 else 0 := fun j => by
      fin_cases j <;> simp [e2, basisVec, stdBasis]
    fin_cases i
    · change (crossProduct (toFun3 e3) (toFun3 x_star)) 0 = (R₁ • e2).ofLp 0
      simp [x_star, crossProduct, toFun3, he1_i, he2_i]
    · change (crossProduct (toFun3 e3) (toFun3 x_star)) 1 = (R₁ • e2).ofLp 1
      simp [x_star, crossProduct, toFun3, he1_i, he2_i]
    · change (crossProduct (toFun3 e3) (toFun3 x_star)) 2 = (R₁ • e2).ofLp 2
      simp [x_star, crossProduct, toFun3, he1_i, he2_i]
  have he2_norm : ‖e2‖ = 1 := by simp [e2, basisVec]
  have h_lead_norm : ‖SpinOneLeading x_star‖ = R₁ ^ (-(5 : ℝ) / 4) := by
    unfold SpinOneLeading
    rw [hx_norm, h_cross_star, smul_smul, norm_smul, he2_norm, mul_one,
      Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hR₁_pos.le _) hR₁_pos.le),
      ← Real.rpow_add_one hR₁_pos.ne' (-(9 : ℝ) / 4)]
    congr 1; ring
  have h_bad := h_tail_half x_star (hx_norm.symm.le)
  rw [hV_zero x_star, zero_sub, norm_neg, h_lead_norm, hx_norm] at h_bad
  have h_rpow_pos : 0 < R₁ ^ (-(5 : ℝ) / 4) := Real.rpow_pos_of_pos hR₁_pos _
  linarith

end
