import C1EulerLiouville.Defs
import C1EulerLiouville.AnalyticBridge
import C1EulerLiouville.BridgeLemmas
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Complex.Basic

open Polynomial
open scoped InnerProductSpace Matrix Polynomial

noncomputable section

/-! ### Explicit `3×3` Characteristic Polynomial & Root Helpers -/

private def s2Mat3 (A : Mat3) : ℝ :=
  (A 0 0 * A 1 1 - A 0 1 * A 1 0) +
  (A 0 0 * A 2 2 - A 0 2 * A 2 0) +
  (A 1 1 * A 2 2 - A 1 2 * A 2 1)

private lemma charpoly_mat3_explicit (A : Mat3) :
    A.charpoly = X ^ 3 - C (Matrix.trace A) * X ^ 2 + C (s2Mat3 A) * X - C (Matrix.det A) := by
  unfold Matrix.charpoly Matrix.charmatrix s2Mat3
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  simp [Matrix.trace, Fin.sum_univ_three]
  ring

private lemma eval_charpoly_eq_det_sub (A : Mat3) (μ : ℝ) :
    (A.charpoly).eval μ = Matrix.det (μ • (1 : Mat3) - A) := by
  rw [charpoly_mat3_explicit, Matrix.det_fin_three, Matrix.det_fin_three]
  simp [s2Mat3, Matrix.trace, Fin.sum_univ_three]
  ring

private lemma isRoot_charpoly_of_eigenvector {A : Mat3} {r : ℝ} {v : Fin 3 → ℝ}
    (hv : v ≠ 0) (heig : A *ᵥ v = r • v) :
    (A.charpoly).IsRoot r := by
  rw [Polynomial.IsRoot.def, eval_charpoly_eq_det_sub]
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨v, hv, ?_⟩
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, heig, sub_self]

private lemma exists_real_root_gt_m {m k : ℝ} {A : Mat3} (hk : m < k)
    (hbad : ∃ v : Vec3, v ≠ 0 ∧ m * ‖v‖ ^ 2 < ⟪v, ofFun3 (symPart A *ᵥ toFun3 v)⟫_ℝ)
    (heig : A *ᵥ toFun3 (axialVec A) = k • toFun3 (axialVec A)) :
    ∃ r : ℝ, m < r ∧ (A.charpoly).IsRoot r := by
  by_cases hax : axialVec A = 0
  · have hsym : A = Aᵀ := (axialVec_eq_zero_iff_symmetric A).mp hax
    have hsymPart_eq : symPart A = A := by
      ext i j
      have hij : A j i = A i j := by
        have := congrArg (fun M : Mat3 => M i j) hsym
        simpa [Matrix.transpose_apply] using this.symm
      simp [symPart, Matrix.transpose_apply, hij]
      ring
    set hS : (symPart A).IsHermitian := isHermitian_symPart A
    let ub : OrthonormalBasis (Fin 3) ℝ Vec3 := hS.eigenvectorBasis
    have hmul_ub : ∀ i : Fin 3, ofFun3 (symPart A *ᵥ toFun3 (ub i)) = (hS.eigenvalues i) • ub i := by
      intro i
      have hm_ub := hS.mulVec_eigenvectorBasis i
      have htf : toFun3 (ub i) = ⇑(ub i) := rfl
      rw [htf, hm_ub]
      ext j
      rfl
    have hex_i : ∃ i : Fin 3, m < hS.eigenvalues i := by
      rcases hbad with ⟨v, _, hv_gt⟩
      by_contra! hall
      have hexp : v = ∑ i : Fin 3, ⟪ub i, v⟫_ℝ • ub i := (ub.sum_repr' v).symm
      have hSv : ofFun3 (symPart A *ᵥ toFun3 v) =
          ∑ i : Fin 3, (⟪ub i, v⟫_ℝ * hS.eigenvalues i) • ub i := by
        have htf_lin : toFun3 v = ∑ i : Fin 3, ⟪ub i, v⟫_ℝ • toFun3 (ub i) := by
          conv_lhs => rw [hexp]
          simp [toFun3, map_sum, map_smul]
        rw [htf_lin, Matrix.mulVec_sum]
        unfold ofFun3
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.mulVec_smul, map_smul]
        change ⟪ub i, v⟫_ℝ • ofFun3 (symPart A *ᵥ toFun3 (ub i)) = _
        rw [hmul_ub i, smul_smul]
      have hortho : ∀ i j : Fin 3, ⟪ub i, ub j⟫_ℝ = if i = j then 1 else 0 := by
        intro i j
        by_cases hij : i = j
        · subst hij; rw [if_pos rfl, real_inner_self_eq_norm_sq, ub.orthonormal.1 i, one_pow]
        · rw [if_neg hij, ub.orthonormal.2 hij]
      have hnorm_sq : ‖v‖ ^ 2 = ∑ i : Fin 3, (⟪ub i, v⟫_ℝ) ^ 2 := by
        have hp := ub.sum_sq_norm_inner_right v
        rw [← hp]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [Real.norm_eq_abs, sq_abs]
      have hquad : ⟪v, ofFun3 (symPart A *ᵥ toFun3 v)⟫_ℝ =
          ∑ i : Fin 3, hS.eigenvalues i * (⟪ub i, v⟫_ℝ) ^ 2 := by
        rw [hSv]
        conv_lhs => rw [hexp]
        simp [inner_sum, sum_inner, inner_smul_left, inner_smul_right, hortho]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      have hle : ∑ i : Fin 3, hS.eigenvalues i * (⟪ub i, v⟫_ℝ) ^ 2 ≤
          ∑ i : Fin 3, m * (⟪ub i, v⟫_ℝ) ^ 2 :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hall i) (sq_nonneg _)
      rw [← Finset.mul_sum, ← hnorm_sq, ← hquad] at hle
      linarith
    rcases hex_i with ⟨i, hi⟩
    refine ⟨hS.eigenvalues i, hi, ?_⟩
    have hv_ne : ⇑(ub i) ≠ (0 : Fin 3 → ℝ) := by
      intro h0
      apply ub.orthonormal.ne_zero i
      ext j
      exact congrFun h0 j
    have heig_i : A *ᵥ ⇑(ub i) = (hS.eigenvalues i) • ⇑(ub i) :=
      (congrArg (fun M : Mat3 => M *ᵥ ⇑(ub i)) hsymPart_eq.symm).trans
        (hS.mulVec_eigenvectorBasis i)
    exact isRoot_charpoly_of_eigenvector hv_ne heig_i
  · have hw_ne : toFun3 (axialVec A) ≠ 0 := by
      intro h0
      apply hax
      have h1 := congrArg ofFun3 h0
      rw [ofFun3_toFun3] at h1
      exact h1.trans (map_zero _)
    exact ⟨k, hk, isRoot_charpoly_of_eigenvector hw_ne heig⟩

/-! ### Frozen Exports 27–28: Matrix Spectral Theorems -/

theorem bad_matrix_neg_real_part_eigenvalue {m k : ℝ} {A : Mat3} (hm : 0 < m) (hk : m < k)
    (htr : Matrix.trace A = m)
    (hbad : ∃ v : Vec3, v ≠ 0 ∧ m * ‖v‖ ^ 2 < ⟪v, ofFun3 (symPart A *ᵥ toFun3 v)⟫_ℝ)
    (heig : A *ᵥ toFun3 (axialVec A) = k • toFun3 (axialVec A)) :
    ∃ μ : ℂ, ((A.charpoly).map (algebraMap ℝ ℂ)).IsRoot μ ∧ μ.re < 0 := by
  let _ := hm
  rcases exists_real_root_gt_m hk hbad heig with ⟨r, hmr, hr_root⟩
  set s₂ : ℝ := s2Mat3 A
  have hr_eval : r ^ 3 - m * r ^ 2 + s₂ * r - Matrix.det A = 0 := by
    have he := hr_root
    rw [Polynomial.IsRoot.def, charpoly_mat3_explicit, htr] at he
    simpa [s₂] using he
  have hdet_eq : Matrix.det A = r ^ 3 - m * r ^ 2 + s₂ * r := by linarith
  set b₁ : ℝ := r - m
  set c₁ : ℝ := r ^ 2 - m * r + s₂
  have hb₁_pos : 0 < b₁ := by dsimp [b₁]; linarith
  have hfac : A.charpoly = (X - C r) * (X ^ 2 + C b₁ * X + C c₁) := by
    rw [charpoly_mat3_explicit, htr, hdet_eq]
    dsimp [b₁, c₁, s₂]
    simp only [map_sub, map_add, map_mul, map_pow]
    ring
  set Δ : ℝ := b₁ ^ 2 - 4 * c₁
  by_cases hΔ : 0 ≤ Δ
  · set x₀ : ℝ := (-b₁ - Real.sqrt Δ) / 2
    refine ⟨(x₀ : ℂ), ?_, ?_⟩
    · rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def, hfac]
      have hsq : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔ
      have hx0_quad : x₀ ^ 2 + b₁ * x₀ + c₁ = 0 := by
        dsimp [x₀]
        calc
          ((-b₁ - Real.sqrt Δ) / 2) ^ 2 + b₁ * ((-b₁ - Real.sqrt Δ) / 2) + c₁
              = (Real.sqrt Δ ^ 2 - (b₁ ^ 2 - 4 * c₁)) / 4 := by ring
          _ = 0 := by rw [hsq]; dsimp [Δ]; ring
      have hx0_c : (x₀ : ℂ) ^ 2 + (b₁ : ℂ) * (x₀ : ℂ) + (c₁ : ℂ) = 0 := by
        exact_mod_cast hx0_quad
      simp only [map_mul, map_sub, map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
      change ((x₀ : ℂ) - (r : ℂ)) * ((x₀ : ℂ) ^ 2 + (b₁ : ℂ) * (x₀ : ℂ) + (c₁ : ℂ)) = 0
      rw [hx0_c, mul_zero]
    · simp only [Complex.ofReal_re]
      have hsqrt_nn : 0 ≤ Real.sqrt Δ := Real.sqrt_nonneg Δ
      dsimp [x₀]
      linarith
  · have hΔ' : Δ < 0 := lt_of_not_ge hΔ
    set y₀ : ℝ := Real.sqrt (-Δ) / 2
    set μ : ℂ := ⟨-b₁ / 2, y₀⟩
    refine ⟨μ, ?_, ?_⟩
    · rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def, hfac]
      have hsq : Real.sqrt (-Δ) ^ 2 = -Δ := Real.sq_sqrt (by linarith)
      have hμ_quad : μ ^ 2 + (b₁ : ℂ) * μ + (c₁ : ℂ) = 0 := by
        apply Complex.ext
        · simp [μ, y₀, sq]
          calc
            -b₁ / 2 * (-b₁ / 2) - Real.sqrt (-Δ) / 2 * (Real.sqrt (-Δ) / 2) +
                b₁ * (-b₁ / 2) + c₁
                = (-b₁ ^ 2 - Real.sqrt (-Δ) ^ 2 + 4 * c₁) / 4 := by ring
            _ = 0 := by rw [hsq]; dsimp [Δ]; ring
        · simp [μ, y₀, sq]
          ring
      simp only [map_mul, map_sub, map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
      change (μ - (r : ℂ)) * (μ ^ 2 + (b₁ : ℂ) * μ + (c₁ : ℂ)) = 0
      rw [hμ_quad, mul_zero]
    · show -b₁ / 2 < 0
      linarith

theorem bad_matrix_rank2_and_simple_zero {m k : ℝ} {A : Mat3} (hm : 0 < m) (hk : m < k)
    (htr : Matrix.trace A = m)
    (hbad : ∃ v : Vec3, v ≠ 0 ∧ m * ‖v‖ ^ 2 < ⟪v, ofFun3 (symPart A *ᵥ toFun3 v)⟫_ℝ)
    (heig : A *ᵥ toFun3 (axialVec A) = k • toFun3 (axialVec A))
    (hdet : Matrix.det A = 0) :
    Matrix.rank A = 2 ∧ Polynomial.rootMultiplicity 0 (A.charpoly) = 1 := by
  rcases exists_real_root_gt_m hk hbad heig with ⟨r, hmr, hr_root⟩
  have hr_pos : 0 < r := lt_trans hm hmr
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hmr_neg : m - r < 0 := by linarith
  have hmr_ne : m - r ≠ 0 := hmr_neg.ne
  set s₂ : ℝ := s2Mat3 A
  have hr_eval : r * (r ^ 2 - m * r + s₂) = 0 := by
    have he := hr_root
    rw [Polynomial.IsRoot.def, charpoly_mat3_explicit, htr, hdet] at he
    have he' : r ^ 3 - m * r ^ 2 + s₂ * r - 0 = 0 := by simpa [s₂] using he
    linarith [show r * (r ^ 2 - m * r + s₂) = r ^ 3 - m * r ^ 2 + s₂ * r - 0 by ring]
  have hc₁_zero : r ^ 2 - m * r + s₂ = 0 := (mul_eq_zero.mp hr_eval).resolve_left hr_ne
  have hs₂_eq : s2Mat3 A = m * r - r ^ 2 := by dsimp [s₂] at hc₁_zero; linarith
  set q₀ : Polynomial ℝ := (X - C r) * (X - C (m - r))
  have hfac0 : A.charpoly = q₀ * (X - C 0) ^ 1 := by
    rw [charpoly_mat3_explicit, htr, hdet, hs₂_eq]
    dsimp [q₀]
    simp only [map_sub, map_mul, map_pow, map_zero, pow_one, sub_zero]
    ring
  have hq0_eval : q₀.eval 0 = -(r * (r - m)) := by
    dsimp [q₀]
    simp
  have hq0_not_root : ¬ q₀.IsRoot 0 := by
    rw [Polynomial.IsRoot.def, hq0_eval]
    have : -(r * (r - m)) < 0 := neg_lt_zero.mpr (mul_pos hr_pos (sub_pos.mpr hmr))
    exact this.ne
  have hq0_ne : q₀ ≠ 0 := by
    intro h0
    apply hq0_not_root
    simp [h0]
  -- 1. Simple root 0: rootMultiplicity 0 A.charpoly = 1
  have hmult : Polynomial.rootMultiplicity 0 (A.charpoly) = 1 := by
    rw [hfac0, Polynomial.rootMultiplicity_mul_X_sub_C_pow hq0_ne,
      Polynomial.rootMultiplicity_eq_zero hq0_not_root, zero_add]
  -- 2. Rank A = 2 via kernel dimension ≥ 1 and two independent nonzero-eigenvalue eigenvectors
  have h_rank_le : Matrix.rank A ≤ 2 := by
    rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet with ⟨v₀, hv₀_ne, hv₀_eq⟩
    have hv₀_ker : v₀ ∈ LinearMap.ker A.mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      exact hv₀_eq
    have hspan_ker : Submodule.span ℝ ({v₀} : Set (Fin 3 → ℝ)) ≤ LinearMap.ker A.mulVecLin :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv₀_ker)
    have hker_ge : 1 ≤ Module.finrank ℝ (LinearMap.ker A.mulVecLin) := by
      have h1 : Module.finrank ℝ (Submodule.span ℝ ({v₀} : Set (Fin 3 → ℝ))) = 1 :=
        finrank_span_singleton hv₀_ne
      rw [← h1]
      exact Submodule.finrank_mono hspan_ker
    have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    have hfin3 : Module.finrank ℝ (Fin 3 → ℝ) = 3 := by simp
    unfold Matrix.rank
    omega
  have h_root_mr : (A.charpoly).IsRoot (m - r) := by
    rw [Polynomial.IsRoot.def, hfac0]
    dsimp [q₀]
    simp
  have hdet_r : Matrix.det (r • (1 : Mat3) - A) = 0 := by
    rw [← eval_charpoly_eq_det_sub]; exact hr_root
  have hdet_mr : Matrix.det ((m - r) • (1 : Mat3) - A) = 0 := by
    rw [← eval_charpoly_eq_det_sub]; exact h_root_mr
  rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet_r with ⟨v₁, hv₁_ne, hv₁_sub⟩
  rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet_mr with ⟨v₃, hv₃_ne, hv₃_sub⟩
  have hv₁_eig : A *ᵥ v₁ = r • v₁ := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv₁_sub
    exact hv₁_sub.symm
  have hv₃_eig : A *ᵥ v₃ = (m - r) • v₃ := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv₃_sub
    exact hv₃_sub.symm
  have hv₁_mem : v₁ ∈ LinearMap.range A.mulVecLin :=
    ⟨r⁻¹ • v₁, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_smul, hv₁_eig, smul_smul,
      inv_mul_cancel₀ hr_ne, one_smul]⟩
  have hv₃_mem : v₃ ∈ LinearMap.range A.mulVecLin :=
    ⟨(m - r)⁻¹ • v₃, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_smul, hv₃_eig, smul_smul,
      inv_mul_cancel₀ hmr_ne, one_smul]⟩
  set pair : Fin 2 → (Fin 3 → ℝ) := ![v₁, v₃]
  have h_li : LinearIndependent ℝ pair := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_two] at hg
    dsimp [pair] at hg
    have hAg := congrArg A.mulVecLin hg
    simp only [map_add, map_smul, map_zero, Matrix.mulVecLin_apply, hv₁_eig, hv₃_eig,
      smul_smul] at hAg
    have hcomb : (g 0 * (2 * r - m)) • v₁ = 0 := by
      have hsub := congrArg₂ (· - ·) hAg (congrArg (fun w => (m - r) • w) hg)
      simp only [smul_add, smul_smul, smul_zero, sub_zero] at hsub
      have heq_vec : (g 0 * r) • v₁ + (g 1 * (m - r)) • v₃ -
          (((m - r) * g 0) • v₁ + ((m - r) * g 1) • v₃) =
          (g 0 * (2 * r - m)) • v₁ := by
        ext j
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rwa [heq_vec] at hsub
    have hdiff_ne : 2 * r - m ≠ 0 := by linarith
    have hg0_prod : g 0 * (2 * r - m) = 0 := (smul_eq_zero.mp hcomb).resolve_right hv₁_ne
    have hg0 : g 0 = 0 := (mul_eq_zero.mp hg0_prod).resolve_right hdiff_ne
    have hg1_vec : g 1 • v₃ = 0 := by simpa [hg0] using hg
    have hg1 : g 1 = 0 := (smul_eq_zero.mp hg1_vec).resolve_right hv₃_ne
    intro i
    fin_cases i
    · exact hg0
    · exact hg1
  have h_rank_ge : 2 ≤ Matrix.rank A := by
    have hspan_le : Submodule.span ℝ (Set.range pair) ≤ LinearMap.range A.mulVecLin := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact hv₁_mem
      · exact hv₃_mem
    have hcard : Module.finrank ℝ (Submodule.span ℝ (Set.range pair)) = 2 := by
      rw [finrank_span_eq_card h_li, Fintype.card_fin]
    unfold Matrix.rank
    rw [← hcard]
    exact Submodule.finrank_mono hspan_le
  exact ⟨le_antisymm h_rank_le h_rank_ge, hmult⟩

/-! ### Frozen Exports 29–30: Bad-Equilibrium PDE Spectral Corollaries -/

private lemma trace_jac_drift {b : ℝ} {V : Vec3 → Vec3} (hV : ContDiff ℝ 1 V)
    (hdiv : ∀ x, div3 V x = 0) (p : Vec3) :
    Matrix.trace (jac (drift b V) p) = 3 * b := by
  have hdr : drift b V = (fun x : Vec3 => b • x) + V := by ext x i; simp [drift]
  have hf : fderiv ℝ (drift b V) p = b • ContinuousLinearMap.id ℝ Vec3 + fderiv ℝ V p := by
    rw [hdr]
    exact (((hasFDerivAt_id p).const_smul b).add ((hV.differentiable one_ne_zero p).hasFDerivAt)).fderiv
  have hid_mat : LinearMap.toMatrix stdBasis.toBasis stdBasis.toBasis
      (ContinuousLinearMap.id ℝ Vec3).toLinearMap = (1 : Mat3) :=
    LinearMap.toMatrix_id stdBasis.toBasis
  have hjac : jac (drift b V) p = b • (1 : Mat3) + jac V p := by
    unfold jac fderivToMat3
    rw [hf, ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
      map_add, map_smul, hid_mat]
  rw [hjac, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
  have hd : Matrix.trace (jac V p) = 0 := hdiv p
  rw [hd]
  simp [mul_comm]

private lemma mulVec_jac_drift_axial {a b : ℝ} {V : Vec3 → Vec3} {P : Vec3 → ℝ}
    (hV : ContDiff ℝ 1 V) (flow : CompleteC1Flow (drift b V))
    (hcw : C1CauchyWeber a b V P flow) {p : Vec3} (hp : drift b V p = 0) :
    jac (drift b V) p *ᵥ toFun3 (axialVec (jac (drift b V) p)) =
      (a + 2 * b) • toFun3 (axialVec (jac (drift b V) p)) := by
  rw [axialVec_jac_drift b V p]
  have hclm := toFun3_apply_clm (fderiv ℝ (drift b V) p) (curl3 V p)
  unfold jac
  rw [← hclm, drift_jac_curl_at_eq hV flow hcw hp]
  rfl

theorem bad_eq_neg_real_part_eigenvalue {a b : ℝ} (hb : 0 < b) (hab : b < a)
    {V : Vec3 → Vec3} {P : Vec3 → ℝ} (hsol : ProfileSolution a b V P)
    (flow : CompleteC1Flow (drift b V)) (hcw : C1CauchyWeber a b V P flow)
    {p : Vec3} (hp : IsBadEquilibrium b V p) :
    ∃ μ : ℂ, (((jac (drift b V) p).charpoly).map (algebraMap ℝ ℂ)).IsRoot μ ∧ μ.re < 0 := by
  rcases hsol with ⟨hV, _, hdiv, _⟩
  rcases hp with ⟨hp_zero, hbad⟩
  exact bad_matrix_neg_real_part_eigenvalue
    (m := 3 * b) (k := a + 2 * b)
    (by linarith) (by linarith)
    (trace_jac_drift hV hdiv p)
    hbad
    (mulVec_jac_drift_axial hV flow hcw hp_zero)

theorem bad_eq_rank2_and_simple_zero {a b : ℝ} (hb : 0 < b) (hab : b < a)
    {V : Vec3 → Vec3} {P : Vec3 → ℝ} (hsol : ProfileSolution a b V P)
    (flow : CompleteC1Flow (drift b V)) (hcw : C1CauchyWeber a b V P flow)
    {p : Vec3} (hp : IsBadEquilibrium b V p) (hdet : Matrix.det (jac (drift b V) p) = 0) :
    Matrix.rank (jac (drift b V) p) = 2 ∧ Polynomial.rootMultiplicity 0 ((jac (drift b V) p).charpoly) = 1 := by
  rcases hsol with ⟨hV, _, hdiv, _⟩
  rcases hp with ⟨hp_zero, hbad⟩
  exact bad_matrix_rank2_and_simple_zero
    (m := 3 * b) (k := a + 2 * b)
    (by linarith) (by linarith)
    (trace_jac_drift hV hdiv p)
    hbad
    (mulVec_jac_drift_axial hV flow hcw hp_zero)
    hdet

end
