import C1EulerLiouville.Defs
import C1EulerLiouville.AnalyticBridge
import C1EulerLiouville.BridgeLemmas
import C1EulerLiouville.AlgebraAndSuite7
import C1EulerLiouville.JacobiFormula
import C1EulerLiouville.KelvinCirculation
import C1EulerLiouville.SquareStokes

open scoped InnerProductSpace Matrix Topology
open Filter Metric Set

noncomputable section

/-! ### Frozen Export 39: `C^1` Cauchy–Weber Identity (`build_c1_cauchy_weber`) -/

theorem build_c1_cauchy_weber {a b : ℝ} (hb : 0 < b) (hab : b < a)
    {V : Vec3 → Vec3} {P : Vec3 → ℝ} (hsol : ProfileSolution a b V P)
    (flow : CompleteC1Flow (drift b V)) : C1CauchyWeber a b V P flow := by
  let _ := hb; let _ := hab
  refine ⟨fun x t => ?_⟩
  have hB : ContDiff ℝ 1 (drift b V) := contDiff_drift b hsol.1
  -- Step 1: Infinitesimal circulation identity for any `(e_u, e_v)` via `[0, r]²` Stokes + Kelvin
  have h_inf_circ : ∀ e_u e_v : Vec3,
      ⟪curl3 V (flow.Φ t x), cross3 ((fderiv ℝ (flow.Φ t) x) e_u) ((fderiv ℝ (flow.Φ t) x) e_v)⟫_ℝ =
        Real.exp (-(a - b) * t) * ⟪curl3 V x, cross3 e_u e_v⟫_ℝ := by
    intro e_u e_v
    set aff : Vec2 → Vec3 := fun p => x + p.ofLp 0 • e_u + p.ofLp 1 • e_v
    set aff_lin : Vec2 →L[ℝ] Vec3 :=
      ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).comp
        (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap).smulRight e_u +
      ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).comp
        (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap).smulRight e_v
    have haff_fd : ∀ p : Vec2, HasFDerivAt aff aff_lin p := by
      intro p
      have heq : aff = fun q => x + aff_lin q := by
        ext q i
        simp [aff, aff_lin, EuclideanSpace.equiv]
        ring
      rw [heq]
      exact aff_lin.hasFDerivAt.const_add x
    have haff_cd : ContDiff ℝ 1 aff :=
      contDiff_one_iff_fderiv.mpr ⟨fun p => (haff_fd p).differentiableAt,
        by have heq : fderiv ℝ aff = fun _ => aff_lin := funext fun p => (haff_fd p).fderiv
           rw [heq]; exact continuous_const⟩
    set σ_t : Vec2 → Vec3 := fun p => flow.Φ t (aff p)
    have hσt_cd : ContDiff ℝ 1 σ_t := (flow.h_contDiff_space t).comp haff_cd
    have hσt_fd : ∀ p : Vec2, fderiv ℝ σ_t p = (fderiv ℝ (flow.Φ t) (aff p)).comp aff_lin := by
      intro p
      exact (((flow.h_contDiff_space t).differentiable one_ne_zero (aff p)).hasFDerivAt.comp p
        (haff_fd p)).fderiv
    have haff_e1 : aff_lin SquareStokes.e1_2 = e_u := by
      ext i; simp [aff_lin, SquareStokes.e1_2, EuclideanSpace.equiv]
    have haff_e2 : aff_lin SquareStokes.e2_2 = e_v := by
      ext i; simp [aff_lin, SquareStokes.e2_2, EuclideanSpace.equiv]
    have haff_pt : ∀ u v : ℝ, aff (SquareStokes.pt2 u v) = x + u • e_u + v • e_v := by
      intro u v
      ext i
      simp [aff, SquareStokes.pt2, SquareStokes.e1_2, SquareStokes.e2_2]
    have hΦ0 : flow.Φ 0 = id := funext flow.h_zero
    -- Relate `KelvinCirculation.squareCirc` to `sqSurf` for all `r > 0`
    have h_surf_eq : ∀ r : ℝ, 0 < r →
        SquareStokes.sqSurf (drift b V) σ_t r =
          Real.exp (-(a - b) * t) * SquareStokes.sqSurf (drift b V) aff r := by
      intro r hr
      have hst_t := SquareStokes.c1_square_stokes hB hσt_cd hr.le
      have hst_0 := SquareStokes.c1_square_stokes hB haff_cd hr.le
      have h_swap_ur : ∀ u : ℝ, x + u • e_u + r • e_v = x + r • e_v + u • e_u := fun _ => by abel
      have hbdry_t : SquareStokes.sqBdry (drift b V) σ_t r =
          KelvinCirculation.squareCirc b V flow x e_u e_v r t := by
        unfold SquareStokes.sqBdry KelvinCirculation.squareCirc KelvinCirculation.segCirc
        simp only [σ_t, hσt_fd, ContinuousLinearMap.comp_apply, haff_e1, haff_e2, haff_pt,
          h_swap_ur, zero_smul, add_zero]
      have hbdry_0 : SquareStokes.sqBdry (drift b V) aff r =
          KelvinCirculation.squareCirc b V flow x e_u e_v r 0 := by
        unfold SquareStokes.sqBdry KelvinCirculation.squareCirc KelvinCirculation.segCirc
        simp only [(fun p => (haff_fd p).fderiv), haff_e1, haff_e2, haff_pt, h_swap_ur,
          hΦ0, id_eq, fderiv_id, ContinuousLinearMap.id_apply, zero_smul, add_zero]
      rw [← hst_t, ← hst_0, hbdry_t, hbdry_0]
      exact KelvinCirculation.squareCirc_eq_exp_mul_zero hsol flow x e_u e_v r t
    -- Divide by `r^2` and pass `r → 0⁺`
    have htend_lhs := SquareStokes.tendsto_div_sq_double_integral
      (SquareStokes.continuous_surfIntegrand hB hσt_cd)
    have htend_rhs := (SquareStokes.tendsto_div_sq_double_integral
      (SquareStokes.continuous_surfIntegrand hB haff_cd)).const_mul
      (Real.exp (-(a - b) * t))
    have hev_eq : (fun r : ℝ => (r ^ 2)⁻¹ * SquareStokes.sqSurf (drift b V) σ_t r) =ᶠ[𝓝[>] 0]
        (fun r : ℝ => Real.exp (-(a - b) * t) * ((r ^ 2)⁻¹ * SquareStokes.sqSurf (drift b V) aff r)) := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      rw [mem_Ioi] at hr
      rw [h_surf_eq r hr]
      ring
    have hlim_eq := tendsto_nhds_unique htend_lhs (htend_rhs.congr' hev_eq.symm)
    change ⟪curl3 (drift b V) (σ_t (SquareStokes.pt2 0 0)),
        cross3 ((fderiv ℝ σ_t (SquareStokes.pt2 0 0)) SquareStokes.e1_2)
          ((fderiv ℝ σ_t (SquareStokes.pt2 0 0)) SquareStokes.e2_2)⟫_ℝ =
      Real.exp (-(a - b) * t) *
        ⟪curl3 (drift b V) (aff (SquareStokes.pt2 0 0)),
          cross3 ((fderiv ℝ aff (SquareStokes.pt2 0 0)) SquareStokes.e1_2)
            ((fderiv ℝ aff (SquareStokes.pt2 0 0)) SquareStokes.e2_2)⟫_ℝ at hlim_eq
    have hpt00 : SquareStokes.pt2 0 0 = 0 := by simp [SquareStokes.pt2]
    have haff0 : aff 0 = x := by simp [aff]
    rw [hpt00, hσt_fd 0, (haff_fd 0).fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, haff_e1, haff_e2] at hlim_eq
    change ⟪curl3 (drift b V) (flow.Φ t (aff 0)), _⟫_ℝ = _ at hlim_eq
    rw [haff0, show curl3 (drift b V) (flow.Φ t x) = curl3 V (flow.Φ t x) from axialVec_jac_drift b V _,
      show curl3 (drift b V) x = curl3 V x from axialVec_jac_drift b V _] at hlim_eq
    exact hlim_eq

  -- Step 2: Cofactor + Jacobi inversion (`F * (cof3 F)ᵀ = det F • 1 = exp (3 b t) • 1`)
  set F : Mat3 := jac (flow.Φ t) x
  have hdet_F : Matrix.det F = Real.exp ((3 * b) * t) :=
    JacobiFormula.det_jac_flow_eq_exp hsol.1 hsol.2.2.1 flow x t
  have hcof_vec : ∀ (e_u e_v : Vec3),
      cross3 ((fderiv ℝ (flow.Φ t) x) e_u) ((fderiv ℝ (flow.Φ t) x) e_v) =
        ofFun3 (cof3 F *ᵥ toFun3 (cross3 e_u e_v)) := by
    intro e_u e_v
    have hu : (fderiv ℝ (flow.Φ t) x) e_u = ofFun3 (F *ᵥ toFun3 e_u) := by
      have hm := congrArg ofFun3 (toFun3_apply_clm (fderiv ℝ (flow.Φ t) x) e_u)
      rwa [ofFun3_toFun3] at hm
    have hv : (fderiv ℝ (flow.Φ t) x) e_v = ofFun3 (F *ᵥ toFun3 e_v) := by
      have hm := congrArg ofFun3 (toFun3_apply_clm (fderiv ℝ (flow.Φ t) x) e_v)
      rwa [ofFun3_toFun3] at hm
    rw [hu, hv]
    exact (cofactor_transpose_and_cross F e_u e_v).2
  have h_basis_cross :
      cross3 e2 e3 = basisVec 0 ∧ cross3 e3 e1 = basisVec 1 ∧ cross3 e1 e2 = basisVec 2 := by
    refine ⟨?_, ?_, ?_⟩
    · ext i; fin_cases i <;> simp [cross3, crossProduct, toFun3, ofFun3, e2, e3, basisVec, stdBasis]
    · ext i; fin_cases i <;> simp [cross3, crossProduct, toFun3, ofFun3, e3, e1, basisVec, stdBasis]
    · ext i; fin_cases i <;> simp [cross3, crossProduct, toFun3, ofFun3, e1, e2, basisVec, stdBasis]
  have h_adj_omega : Matrix.adjugate F *ᵥ toFun3 (curl3 V (flow.Φ t x)) =
      Real.exp (-(a - b) * t) • toFun3 (curl3 V x) := by
    have h_entry : ∀ i : Fin 3,
        ⟪curl3 V (flow.Φ t x), ofFun3 (cof3 F *ᵥ toFun3 (basisVec i))⟫_ℝ =
          Real.exp (-(a - b) * t) * ⟪curl3 V x, basisVec i⟫_ℝ := by
      intro i
      fin_cases i
      · change ⟪curl3 V (flow.Φ t x), ofFun3 (cof3 F *ᵥ toFun3 (basisVec 0))⟫_ℝ =
          Real.exp (-(a - b) * t) * ⟪curl3 V x, basisVec 0⟫_ℝ
        rw [← h_basis_cross.1, ← hcof_vec]; exact h_inf_circ e2 e3
      · change ⟪curl3 V (flow.Φ t x), ofFun3 (cof3 F *ᵥ toFun3 (basisVec 1))⟫_ℝ =
          Real.exp (-(a - b) * t) * ⟪curl3 V x, basisVec 1⟫_ℝ
        rw [← h_basis_cross.2.1, ← hcof_vec]; exact h_inf_circ e3 e1
      · change ⟪curl3 V (flow.Φ t x), ofFun3 (cof3 F *ᵥ toFun3 (basisVec 2))⟫_ℝ =
          Real.exp (-(a - b) * t) * ⟪curl3 V x, basisVec 2⟫_ℝ
        rw [← h_basis_cross.2.2, ← hcof_vec]; exact h_inf_circ e1 e2
    ext i
    have hi := h_entry i
    rw [inner_eq_dotProduct3, inner_eq_dotProduct3, toFun3_ofFun3] at hi
    have hbi : ∀ k : Fin 3, toFun3 (basisVec i) k = if k = i then 1 else 0 := by
      intro k; fin_cases i <;> fin_cases k <;> simp [toFun3, basisVec, stdBasis]
    have hlhs : dotProduct (toFun3 (curl3 V (flow.Φ t x))) (cof3 F *ᵥ toFun3 (basisVec i)) =
        (Matrix.adjugate F *ᵥ toFun3 (curl3 V (flow.Φ t x))) i := by
      unfold cof3
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, hbi, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have hrhs : dotProduct (toFun3 (curl3 V x)) (toFun3 (basisVec i)) =
        (toFun3 (curl3 V x)) i := by
      simp [dotProduct, hbi]
    rw [hlhs, hrhs] at hi
    simpa [Pi.smul_apply, smul_eq_mul] using hi
  have hmul_F := congrArg (fun v => F *ᵥ v) h_adj_omega
  rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec,
    hdet_F, Matrix.mulVec_smul] at hmul_F
  have h_toFun : toFun3 (curl3 V (flow.Φ t x)) =
      Real.exp (-(a + 2 * b) * t) • (F *ᵥ toFun3 (curl3 V x)) := by
    have hm := congrArg (fun v => Real.exp (-(3 * b) * t) • v) hmul_F
    rw [smul_smul, smul_smul, ← Real.exp_add, ← Real.exp_add] at hm
    have h0 : -(3 * b) * t + (3 * b) * t = 0 := by ring
    have hk : -(3 * b) * t + -(a - b) * t = -(a + 2 * b) * t := by ring
    rw [h0, hk, Real.exp_zero, one_smul] at hm
    exact hm
  have h_ofFun := congrArg ofFun3 h_toFun
  have h_fderiv_app : ofFun3 (F *ᵥ toFun3 (curl3 V x)) = (fderiv ℝ (flow.Φ t) x) (curl3 V x) := by
    have hm := congrArg ofFun3 (toFun3_apply_clm (fderiv ℝ (flow.Φ t) x) (curl3 V x))
    rw [ofFun3_toFun3] at hm
    exact hm.symm
  have h_smul_ofFun : ∀ (c : ℝ) (v : Fin 3 → ℝ), ofFun3 (c • v) = c • ofFun3 v :=
    fun c v => (EuclideanSpace.equiv (Fin 3) ℝ).symm.map_smul c v
  rw [ofFun3_toFun3, h_smul_ofFun, h_fderiv_app] at h_ofFun
  exact h_ofFun

end
