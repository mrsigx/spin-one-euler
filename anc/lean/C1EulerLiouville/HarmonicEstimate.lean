import C1EulerLiouville.Defs
import C1EulerLiouville.AnalyticBridge
import C1EulerLiouville.BridgeLemmas
import C1EulerLiouville.AlgebraAndSuite7
import C1EulerLiouville.JacobiFormula
import C1EulerLiouville.SmoothMollifier
import C1EulerLiouville.HarmonicMeanValue

open scoped InnerProductSpace Matrix Topology
open Filter Metric Set HarmonicMeanValue

noncomputable section

namespace HarmonicEstimate

private lemma d1_lin_comb3 {f₀ f₁ f₂ : Vec3 → ℝ} {c₀ c₁ c₂ : ℝ} {y : Vec3}
    (h₀ : DifferentiableAt ℝ f₀ y) (h₁ : DifferentiableAt ℝ f₁ y)
    (h₂ : DifferentiableAt ℝ f₂ y) (k : Fin 3) :
    d1 (fun z => c₀ * f₀ z + c₁ * f₁ z + c₂ * f₂ z) k y =
      c₀ * d1 f₀ k y + c₁ * d1 f₁ k y + c₂ * d1 f₂ k y := by
  have hfn : (fun z => c₀ * f₀ z + c₁ * f₁ z + c₂ * f₂ z) =
      ((fun z => c₀ * f₀ z) + (fun z => c₁ * f₁ z)) + (fun z => c₂ * f₂ z) := rfl
  change (fderiv ℝ (fun z => c₀ * f₀ z + c₁ * f₁ z + c₂ * f₂ z) y) (basisVec k) = _
  rw [hfn, ((((h₀.hasFDerivAt.const_mul c₀).add (h₁.hasFDerivAt.const_mul c₁)).add
    (h₂.hasFDerivAt.const_mul c₂))).fderiv]
  simp [d1, smul_eq_mul]

/-- Orthogonal matrix + CLM extending any unit vector `e_dir` as column `2`. -/
private lemma exists_ortho_frame_col2 {e_dir : Vec3} (he : ‖e_dir‖ = 1) :
    ∃ (A : Mat3) (Q : Vec3 →L[ℝ] Vec3),
      (∀ z : Vec3, Q z = ofFun3 (A *ᵥ toFun3 z)) ∧
      Q (basisVec 2) = e_dir ∧
      A * Aᵀ = 1 ∧
      ∀ z : Vec3, ‖Q z‖ = ‖z‖ := by
  have he_sq : ‖e_dir‖ ^ 2 = 1 := by rw [he]; norm_num
  have hnot_both_zero : ¬ (cross3 e_dir (basisVec 0) = 0 ∧ cross3 e_dir (basisVec 1) = 0) := by
    rintro ⟨hc0, hc1⟩
    have h1 : (cross3 e_dir (basisVec 0)).ofLp 1 = 0 := by rw [hc0]; rfl
    have h2 : (cross3 e_dir (basisVec 0)).ofLp 2 = 0 := by rw [hc0]; rfl
    have h3 : (cross3 e_dir (basisVec 1)).ofLp 2 = 0 := by rw [hc1]; rfl
    simp [cross3, crossProduct, toFun3, ofFun3, basisVec, stdBasis] at h1 h2 h3
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at he_sq
    nlinarith
  obtain ⟨c₀, hc₀_def⟩ : ∃ c₀ : Vec3,
      c₀ = if cross3 e_dir (basisVec 0) ≠ 0 then cross3 e_dir (basisVec 0)
           else cross3 e_dir (basisVec 1) := ⟨_, rfl⟩
  have hc₀_ne : c₀ ≠ 0 := by
    rw [hc₀_def]
    split_ifs with h0
    · exact h0
    · rw [not_not] at h0
      exact fun h1 => hnot_both_zero ⟨h0, h1⟩
  have hc₀_orth : ⟪c₀, e_dir⟫_ℝ = 0 := by
    have hcr_orth : ∀ v : Vec3, ⟪cross3 e_dir v, e_dir⟫_ℝ = 0 := by
      intro v
      rw [inner_eq_dotProduct3]
      simp [cross3, crossProduct, dotProduct, toFun3, ofFun3, Fin.sum_univ_three]
      ring
    rw [hc₀_def]
    split_ifs <;> exact hcr_orth _
  have hc₀_pos : 0 < ‖c₀‖ := norm_pos_iff.mpr hc₀_ne
  obtain ⟨q₀, hq₀_def⟩ : ∃ q₀ : Vec3, q₀ = ‖c₀‖⁻¹ • c₀ := ⟨_, rfl⟩
  have hq₀_norm : ‖q₀‖ = 1 := by
    rw [hq₀_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc₀_pos.le),
      inv_mul_cancel₀ hc₀_pos.ne']
  have hq₀_orth : ⟪q₀, e_dir⟫_ℝ = 0 := by
    rw [hq₀_def, real_inner_smul_left, hc₀_orth, mul_zero]
  obtain ⟨q₁, hq₁_def⟩ : ∃ q₁ : Vec3, q₁ = cross3 e_dir q₀ := ⟨_, rfl⟩
  have hq₁_e : ⟪q₁, e_dir⟫_ℝ = 0 := by
    rw [hq₁_def, inner_eq_dotProduct3]
    simp [cross3, crossProduct, dotProduct, toFun3, ofFun3, Fin.sum_univ_three]
    ring
  have hq₁_q₀ : ⟪q₁, q₀⟫_ℝ = 0 := by
    rw [hq₁_def, inner_eq_dotProduct3]
    simp [cross3, crossProduct, dotProduct, toFun3, ofFun3, Fin.sum_univ_three]
    ring
  have hq₁_sq : ‖q₁‖ ^ 2 = 1 := by
    have hq₀_sq : ‖q₀‖ ^ 2 = 1 := by rw [hq₀_norm]; norm_num
    have h_ip : ⟪q₀, e_dir⟫_ℝ = 0 := hq₀_orth
    rw [hq₁_def, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at he_sq hq₀_sq
    rw [inner_eq_dotProduct3] at h_ip
    simp only [dotProduct, Fin.sum_univ_three, toFun3] at h_ip
    change q₀.ofLp 0 * e_dir.ofLp 0 + q₀.ofLp 1 * e_dir.ofLp 1 + q₀.ofLp 2 * e_dir.ofLp 2 = 0 at h_ip
    have hc0 : (cross3 e_dir q₀).ofLp 0 = e_dir.ofLp 1 * q₀.ofLp 2 - e_dir.ofLp 2 * q₀.ofLp 1 := rfl
    have hc1 : (cross3 e_dir q₀).ofLp 1 = e_dir.ofLp 2 * q₀.ofLp 0 - e_dir.ofLp 0 * q₀.ofLp 2 := rfl
    have hc2 : (cross3 e_dir q₀).ofLp 2 = e_dir.ofLp 0 * q₀.ofLp 1 - e_dir.ofLp 1 * q₀.ofLp 0 := rfl
    rw [hc0, hc1, hc2]
    have hlag : (e_dir.ofLp 1 * q₀.ofLp 2 - e_dir.ofLp 2 * q₀.ofLp 1) ^ 2 +
        (e_dir.ofLp 2 * q₀.ofLp 0 - e_dir.ofLp 0 * q₀.ofLp 2) ^ 2 +
        (e_dir.ofLp 0 * q₀.ofLp 1 - e_dir.ofLp 1 * q₀.ofLp 0) ^ 2 =
        (e_dir.ofLp 0 ^ 2 + e_dir.ofLp 1 ^ 2 + e_dir.ofLp 2 ^ 2) *
          (q₀.ofLp 0 ^ 2 + q₀.ofLp 1 ^ 2 + q₀.ofLp 2 ^ 2) -
        (q₀.ofLp 0 * e_dir.ofLp 0 + q₀.ofLp 1 * e_dir.ofLp 1 + q₀.ofLp 2 * e_dir.ofLp 2) ^ 2 := by ring
    rw [hlag, he_sq, hq₀_sq, h_ip]
    norm_num
  have hq₁_norm : ‖q₁‖ = 1 := by nlinarith [norm_nonneg q₁]
  have hq₀_q₁ : ⟪q₀, q₁⟫_ℝ = 0 := by rw [real_inner_comm]; exact hq₁_q₀
  have he_q₀ : ⟪e_dir, q₀⟫_ℝ = 0 := by rw [real_inner_comm]; exact hq₀_orth
  have he_q₁ : ⟪e_dir, q₁⟫_ℝ = 0 := by rw [real_inner_comm]; exact hq₁_e
  obtain ⟨A, hA_def⟩ : ∃ A : Mat3, A = Matrix.of fun i j =>
      if j = 0 then q₀.ofLp i else if j = 1 then q₁.ofLp i else e_dir.ofLp i := ⟨_, rfl⟩
  have hcol_dot : ∀ u v : Vec3, dotProduct (toFun3 u) (toFun3 v) = ⟪u, v⟫_ℝ :=
    fun u v => (inner_eq_dotProduct3 u v).symm
  have h_self_ip : ∀ u : Vec3, ⟪u, u⟫_ℝ = ‖u‖ ^ 2 := fun u => real_inner_self_eq_norm_sq u
  have hAtA : Aᵀ * A = 1 := by
    ext i j
    have h_ij : (Aᵀ * A) i j =
        ⟪if i = 0 then q₀ else if i = 1 then q₁ else e_dir,
          if j = 0 then q₀ else if j = 1 then q₁ else e_dir⟫_ℝ := by
      rw [Matrix.mul_apply, ← hcol_dot]
      simp only [dotProduct, hA_def, Matrix.transpose_apply, Matrix.of_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      fin_cases i <;> fin_cases j <;> simp [toFun3]
    rw [h_ij]
    fin_cases i <;> fin_cases j <;>
      simp [hq₀_norm, hq₁_norm, he, hq₀_orth, he_q₀, hq₁_e, he_q₁, hq₁_q₀, hq₀_q₁]
  have hAAt : A * Aᵀ = 1 := by
    have hdet1 : Matrix.det (Aᵀ * A) = 1 := by rw [hAtA, Matrix.det_one]
    rw [Matrix.det_mul, Matrix.det_transpose] at hdet1
    have hdet_ne : Matrix.det A ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hdet1; exact zero_ne_one hdet1
    have hassoc : (A * Aᵀ) * (A * Matrix.adjugate A) = A * Matrix.adjugate A := by
      calc
        (A * Aᵀ) * (A * Matrix.adjugate A) = A * (Aᵀ * A) * Matrix.adjugate A := by
          simp [Matrix.mul_assoc]
        _ = A * Matrix.adjugate A := by rw [hAtA, Matrix.mul_one]
    rw [Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one] at hassoc
    have hinv := congrArg (fun M => (Matrix.det A)⁻¹ • M) hassoc
    simpa [inv_smul_smul₀ hdet_ne] using hinv
  let e3_eq := EuclideanSpace.equiv (Fin 3) ℝ
  obtain ⟨Q, hQ_def⟩ : ∃ Q : Vec3 →L[ℝ] Vec3,
      Q = (e3_eq.symm.toLinearMap.comp
        ((Matrix.mulVecLin A).comp e3_eq.toLinearMap)).toContinuousLinearMap := ⟨_, rfl⟩
  have hQ_apply : ∀ z : Vec3, Q z = ofFun3 (A *ᵥ toFun3 z) := by
    intro z; rw [hQ_def]; rfl
  have hQ_b2 : Q (basisVec 2) = e_dir := by
    rw [hQ_apply]
    ext i
    simp [ofFun3, toFun3, Matrix.mulVec, dotProduct, hA_def, basisVec, stdBasis]
  have hQ_norm : ∀ z : Vec3, ‖Q z‖ = ‖z‖ := by
    intro z
    have hsq : ‖Q z‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [← h_self_ip (Q z), ← h_self_ip z, inner_eq_dotProduct3, inner_eq_dotProduct3,
        hQ_apply, toFun3_ofFun3, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.mulVec_mulVec, hAtA, Matrix.one_mulVec]
    nlinarith [norm_nonneg (Q z), norm_nonneg z]
  exact ⟨A, Q, hQ_apply, hQ_b2, hAAt, hQ_norm⟩

/-- If `W` is `C^2` with `div3 W = 0` and `curl3 W = 0` on `ball x₀ R₀`, then `lap3 (⟪w, W ·⟫) = 0` there. -/
private lemma lap3_inner_zero_of_div_curl_zero {W : Vec3 → Vec3} (hW : ContDiff ℝ 2 W)
    {x₀ : Vec3} {R₀ : ℝ} (h_dc : ∀ y ∈ ball x₀ R₀, div3 W y = 0 ∧ curl3 W y = 0)
    (w : Vec3) {y₀ : Vec3} (hy₀ : y₀ ∈ ball x₀ R₀) :
    lap3 (fun y => ⟪w, W y⟫_ℝ) y₀ = 0 := by
  have hW1 : ContDiff ℝ 1 W := hW.of_le one_le_two
  have hW_diff : Differentiable ℝ W := hW1.differentiable one_ne_zero
  set comp_fn : Fin 3 → Vec3 → ℝ := fun i y => ⟪basisVec i, W y⟫_ℝ
  have hcomp_cd : ∀ i : Fin 3, ContDiff ℝ 2 (comp_fn i) :=
    fun i => (InnerProductSpace.toDual ℝ Vec3 (basisVec i)).contDiff.comp hW
  have hd1_comp : ∀ (i j : Fin 3) (y : Vec3),
      d1 (comp_fn i) j y = fderivToMat3 (fderiv ℝ W y) i j := by
    intro i j y
    unfold d1 comp_fn
    have hfd := ((InnerProductSpace.toDual ℝ Vec3 (basisVec i)).hasFDerivAt.comp y
      (hW_diff y).hasFDerivAt).fderiv
    change (fderiv ℝ ((InnerProductSpace.toDual ℝ Vec3 (basisVec i)) ∘ W) y) (basisVec j) = _
    rw [hfd, ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
      JacobiFormula.fderivToMat3_apply]
  have hlap_basis : ∀ i : Fin 3, lap3 (comp_fn i) y₀ = 0 := by
    intro i
    have hd2_eq : ∀ j : Fin 3, d2 (comp_fn i) j y₀ = d1 (d1 (comp_fn j) j) i y₀ := by
      intro j
      have hev_sym : d1 (comp_fn i) j =ᶠ[𝓝 y₀] d1 (comp_fn j) i := by
        filter_upwards [isOpen_ball.mem_nhds hy₀] with y hy
        rw [hd1_comp i j y, hd1_comp j i y]
        have hsym := (axialVec_eq_zero_iff_symmetric (jac W y)).mp (h_dc y hy).2
        have hij := congrFun (congrFun hsym j) i
        unfold jac at hij
        rw [Matrix.transpose_apply] at hij
        exact hij.symm
      have h1 : d2 (comp_fn i) j y₀ = d1 (d1 (comp_fn j) i) j y₀ := by
        change (fderiv ℝ (d1 (comp_fn i) j) y₀) (basisVec j) =
          (fderiv ℝ (d1 (comp_fn j) i) y₀) (basisVec j)
        rw [hev_sym.fderiv_eq]
      rw [h1, comm_d1 (hcomp_cd j) i j y₀]
    unfold lap3
    rw [hd2_eq 0, hd2_eq 1, hd2_eq 2]
    have hdd_diff : ∀ j : Fin 3, DifferentiableAt ℝ (d1 (comp_fn j) j) y₀ :=
      fun j => (contDiff_d1 (hcomp_cd j) j).differentiable one_ne_zero y₀
    have hsum_d1 := (d1_lin_comb3 (c₀ := 1) (c₁ := 1) (c₂ := 1)
      (hdd_diff 0) (hdd_diff 1) (hdd_diff 2) i).symm
    simp only [one_mul] at hsum_d1
    rw [hsum_d1]
    have hev_div : (fun z => d1 (comp_fn 0) 0 z + d1 (comp_fn 1) 1 z + d1 (comp_fn 2) 2 z) =ᶠ[𝓝 y₀]
        (fun _ => (0 : ℝ)) := by
      filter_upwards [isOpen_ball.mem_nhds hy₀] with y hy
      rw [hd1_comp 0 0 y, hd1_comp 1 1 y, hd1_comp 2 2 y]
      have hd := (h_dc y hy).1
      unfold div3 jac Matrix.trace Matrix.diag at hd
      rw [Fin.sum_univ_three] at hd
      exact hd
    change (fderiv ℝ (fun z => d1 (comp_fn 0) 0 z + d1 (comp_fn 1) 1 z + d1 (comp_fn 2) 2 z) y₀)
        (basisVec i) = 0
    rw [hev_div.fderiv_eq, (hasFDerivAt_const (0 : ℝ) y₀).fderiv]
    simp
  have hw_decomp : (fun y : Vec3 => ⟪w, W y⟫_ℝ) =
      fun y => w.ofLp 0 * comp_fn 0 y + w.ofLp 1 * comp_fn 1 y + w.ofLp 2 * comp_fn 2 y := by
    ext y
    have hw_eq : w = w.ofLp 0 • basisVec 0 + w.ofLp 1 • basisVec 1 + w.ofLp 2 • basisVec 2 := by
      ext k; fin_cases k <;> simp [basisVec, stdBasis]
    conv_lhs => rw [hw_eq]
    simp only [comp_fn, inner_add_left, real_inner_smul_left]
  have hd1_lin : ∀ (j : Fin 3) (y : Vec3),
      d1 (fun y => ⟪w, W y⟫_ℝ) j y =
        w.ofLp 0 * d1 (comp_fn 0) j y + w.ofLp 1 * d1 (comp_fn 1) j y +
          w.ofLp 2 * d1 (comp_fn 2) j y := by
    intro j y
    rw [hw_decomp]
    exact d1_lin_comb3 (((hcomp_cd 0).of_le one_le_two).differentiable one_ne_zero y)
      (((hcomp_cd 1).of_le one_le_two).differentiable one_ne_zero y)
      (((hcomp_cd 2).of_le one_le_two).differentiable one_ne_zero y) j
  have hd2_lin : ∀ j : Fin 3,
      d2 (fun y => ⟪w, W y⟫_ℝ) j y₀ =
        w.ofLp 0 * d2 (comp_fn 0) j y₀ + w.ofLp 1 * d2 (comp_fn 1) j y₀ +
          w.ofLp 2 * d2 (comp_fn 2) j y₀ := by
    intro j
    unfold d2
    rw [funext (hd1_lin j)]
    exact d1_lin_comb3 ((contDiff_d1 (hcomp_cd 0) j).differentiable one_ne_zero y₀)
      ((contDiff_d1 (hcomp_cd 1) j).differentiable one_ne_zero y₀)
      ((contDiff_d1 (hcomp_cd 2) j).differentiable one_ne_zero y₀) j
  unfold lap3 at hlap_basis ⊢
  rw [hd2_lin 0, hd2_lin 1, hd2_lin 2]
  linear_combination w.ofLp 0 * hlap_basis 0 + w.ofLp 1 * hlap_basis 1 + w.ofLp 2 * hlap_basis 2

/-- Orthogonal invariance + scaling of `lap3` under `z ↦ x + r • Q z` (`A * Aᵀ = 1`). -/
private lemma lap3_comp_affine_ortho {f : Vec3 → ℝ} (hf : ContDiff ℝ 2 f)
    (x : Vec3) (r : ℝ) {A : Mat3} {Q : Vec3 →L[ℝ] Vec3}
    (hQ : ∀ z : Vec3, Q z = ofFun3 (A *ᵥ toFun3 z))
    (hAAt : A * Aᵀ = 1) (z : Vec3) :
    lap3 (fun w => f (x + r • Q w)) z = r ^ 2 * lap3 f (x + r • Q z) := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le one_le_two
  have hf_diff : Differentiable ℝ f := hf1.differentiable one_ne_zero
  have haff_fd : ∀ w : Vec3, HasFDerivAt (fun v : Vec3 => x + r • Q v) (r • Q) w :=
    fun w => (Q.hasFDerivAt.const_smul r).const_add x
  have hQ_basis : ∀ k : Fin 3,
      Q (basisVec k) = A 0 k • basisVec 0 + A 1 k • basisVec 1 + A 2 k • basisVec 2 := by
    intro k
    rw [hQ]
    ext i
    fin_cases i <;> fin_cases k <;>
      simp [ofFun3, toFun3, Matrix.mulVec, dotProduct, basisVec, stdBasis]
  have hd1_aff : ∀ (g : Vec3 → ℝ), Differentiable ℝ g → ∀ (k : Fin 3) (w : Vec3),
      d1 (fun v => g (x + r • Q v)) k w =
        (r * A 0 k) * d1 g 0 (x + r • Q w) +
        (r * A 1 k) * d1 g 1 (x + r • Q w) +
        (r * A 2 k) * d1 g 2 (x + r • Q w) := by
    intro g hg_diff k w
    unfold d1
    have hfd := ((hg_diff (x + r • Q w)).hasFDerivAt.comp w (haff_fd w)).fderiv
    change (fderiv ℝ (g ∘ fun v => x + r • Q v) w) (basisVec k) = _
    rw [hfd, ContinuousLinearMap.comp_apply, smul_apply, hQ_basis k]
    simp only [map_add, map_smul, smul_eq_mul]
    ring
  have hd2_k : ∀ k : Fin 3,
      d2 (fun w => f (x + r • Q w)) k z =
        r ^ 2 * ∑ i : Fin 3, ∑ j : Fin 3, A i k * A j k * d1 (d1 f i) j (x + r • Q z) := by
    intro k
    unfold d2
    rw [funext (hd1_aff f hf_diff k)]
    have hc_diff : ∀ i : Fin 3, Differentiable ℝ (fun v => d1 f i (x + r • Q v)) :=
      fun i => ((contDiff_d1 hf i).comp (contDiff_const.add
        ((contDiff_const : ContDiff ℝ 1 fun _ : Vec3 => r).smul Q.contDiff))).differentiable one_ne_zero
    have hlin_fd := d1_lin_comb3 (c₀ := r * A 0 k) (c₁ := r * A 1 k) (c₂ := r * A 2 k)
      (hc_diff 0 z) (hc_diff 1 z) (hc_diff 2 z) k
    rw [hlin_fd,
      hd1_aff (d1 f 0) ((contDiff_d1 hf 0).differentiable one_ne_zero) k z,
      hd1_aff (d1 f 1) ((contDiff_d1 hf 1).differentiable one_ne_zero) k z,
      hd1_aff (d1 f 2) ((contDiff_d1 hf 2).differentiable one_ne_zero) k z]
    simp only [Fin.sum_univ_three]
    ring
  have hrow_orth : ∀ i j : Fin 3,
      A i 0 * A j 0 + A i 1 * A j 1 + A i 2 * A j 2 = if i = j then 1 else 0 := by
    intro i j
    have hij := congrFun (congrFun hAAt i) j
    rw [Matrix.mul_apply, Fin.sum_univ_three] at hij
    simp only [Matrix.transpose_apply, Matrix.one_apply] at hij
    exact hij
  unfold lap3
  rw [hd2_k 0, hd2_k 1, hd2_k 2]
  simp only [Fin.sum_univ_three]
  have hr00 := hrow_orth 0 0; have hr01 := hrow_orth 0 1; have hr02 := hrow_orth 0 2
  have hr10 := hrow_orth 1 0; have hr11 := hrow_orth 1 1; have hr12 := hrow_orth 1 2
  have hr20 := hrow_orth 2 0; have hr21 := hrow_orth 2 1; have hr22 := hrow_orth 2 2
  simp only [↓reduceIte, Fin.isValue, show (0 : Fin 3) ≠ 1 by decide,
    show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 0 by decide,
    show (1 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 1 by decide] at hr00 hr01 hr02 hr10 hr11 hr12 hr20 hr21 hr22
  unfold d2
  linear_combination
    (r ^ 2 * d1 (d1 f 0) 0 (x + r • Q z)) * hr00 +
    (r ^ 2 * d1 (d1 f 0) 1 (x + r • Q z)) * hr01 +
    (r ^ 2 * d1 (d1 f 0) 2 (x + r • Q z)) * hr02 +
    (r ^ 2 * d1 (d1 f 1) 0 (x + r • Q z)) * hr10 +
    (r ^ 2 * d1 (d1 f 1) 1 (x + r • Q z)) * hr11 +
    (r ^ 2 * d1 (d1 f 1) 2 (x + r • Q z)) * hr12 +
    (r ^ 2 * d1 (d1 f 2) 0 (x + r • Q z)) * hr20 +
    (r ^ 2 * d1 (d1 f 2) 1 (x + r • Q z)) * hr21 +
    (r ^ 2 * d1 (d1 f 2) 2 (x + r • Q z)) * hr22

end HarmonicEstimate

/-! ### Frozen Export 40: Harmonic Gradient Bound (`build_harmonic_gradient_bound`) -/

theorem build_harmonic_gradient_bound (V : Vec3 → Vec3) : HarmonicGradientBound V := by
  refine ⟨fun hV hdiv hcurl x R M hR hM => ?_⟩
  have hM_nn : 0 ≤ M := le_trans (norm_nonneg (V x)) (hM x (mem_closedBall_self hR.le))
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  by_cases hv : v = 0
  · simp [hv]
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  obtain ⟨e_dir, he_def⟩ : ∃ e_dir : Vec3, e_dir = ‖v‖⁻¹ • v := ⟨_, rfl⟩
  have he_norm : ‖e_dir‖ = 1 := by
    rw [he_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le),
      inv_mul_cancel₀ hv_pos.ne']
  have hv_eq : v = ‖v‖ • e_dir := by rw [he_def, smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul]
  suffices h_unit : ‖(fderiv ℝ V x) e_dir‖ ≤ (3 / R) * M by
    conv_lhs => rw [hv_eq]
    rw [map_smul, norm_smul, Real.norm_of_nonneg hv_pos.le]
    have hm := mul_le_mul_of_nonneg_right h_unit hv_pos.le
    linarith
  by_cases hy_zero : (fderiv ℝ V x) e_dir = 0
  · rw [hy_zero, norm_zero]; positivity
  have hy_pos : 0 < ‖(fderiv ℝ V x) e_dir‖ := norm_pos_iff.mpr hy_zero
  obtain ⟨w_unit, hw_def⟩ : ∃ w_unit : Vec3,
      w_unit = ‖(fderiv ℝ V x) e_dir‖⁻¹ • (fderiv ℝ V x) e_dir := ⟨_, rfl⟩
  have hw_norm : ‖w_unit‖ = 1 := by
    rw [hw_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le),
      inv_mul_cancel₀ hy_pos.ne']
  have hw_ip : ⟪w_unit, (fderiv ℝ V x) e_dir⟫_ℝ = ‖(fderiv ℝ V x) e_dir‖ := by
    rw [hw_def, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hsq : ‖(fderiv ℝ V x) e_dir‖ ^ 2 = ‖(fderiv ℝ V x) e_dir‖ * ‖(fderiv ℝ V x) e_dir‖ := sq _
    rw [hsq, inv_mul_cancel_left₀ hy_pos.ne']
  rw [← hw_ip]
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  rcases HarmonicEstimate.exists_ortho_frame_col2 he_norm with ⟨A, Q, hQ_apply, hQ_b2, hAAt, hQ_norm⟩
  obtain ⟨ε, hε_def⟩ : ∃ ε : ℝ, ε = R / 6 := ⟨_, rfl⟩
  have hε_pos : 0 < ε := by rw [hε_def]; positivity
  have hε_lt : ε < R / 2 := by rw [hε_def]; linarith
  rcases SmoothMollifier.exists_contDiff_nat_div_curl_zero_on_ball 3 hV hdiv hcurl x
    hR hε_pos hε_lt hδ hM with ⟨W, hW_cd3, hW_M, hW_dc, hW_approx⟩
  obtain ⟨r, hr_def⟩ : ∃ r : ℝ, r = (2 / 3) * R := ⟨_, rfl⟩
  have hr_pos : 0 < r := by rw [hr_def]; positivity
  obtain ⟨u, hu_def⟩ : ∃ u : Vec3 → ℝ, u = fun z => ⟪w_unit, W (x + r • Q z)⟫_ℝ := ⟨_, rfl⟩
  have hfW_cd3 : ContDiff ℝ 3 (fun y : Vec3 => ⟪w_unit, W y⟫_ℝ) :=
    (InnerProductSpace.toDual ℝ Vec3 w_unit).contDiff.comp hW_cd3
  have hu_cd3 : ContDiff ℝ 3 u := by
    rw [hu_def]
    exact hfW_cd3.comp (contDiff_const.add
      ((contDiff_const : ContDiff ℝ 3 fun _ : Vec3 => r).smul Q.contDiff))
  have hu_bound : ∀ z ∈ closedBall (0 : Vec3) 1, |u z| ≤ M := by
    intro z hz
    rw [mem_closedBall, dist_zero_right] at hz
    have hy_mem : x + r • Q z ∈ closedBall x (R - ε) := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hr_pos.le, hQ_norm, hr_def, hε_def]
      nlinarith [norm_nonneg z]
    rw [hu_def]
    calc
      |⟪w_unit, W (x + r • Q z)⟫_ℝ| ≤ ‖w_unit‖ * ‖W (x + r • Q z)‖ :=
        abs_real_inner_le_norm _ _
      _ = ‖W (x + r • Q z)‖ := by rw [hw_norm, one_mul]
      _ ≤ M := hW_M _ hy_mem
  have hu_lap : ∀ z ∈ ball (0 : Vec3) (1 + 1 / 8), lap3 u z = 0 := by
    intro z hz
    rw [mem_ball, dist_zero_right] at hz
    have hy_mem : x + r • Q z ∈ ball x (R - ε) := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hr_pos.le, hQ_norm, hr_def, hε_def]
      nlinarith [norm_nonneg z]
    rw [hu_def, HarmonicEstimate.lap3_comp_affine_ortho (hfW_cd3.of_le (by norm_num)) x r hQ_apply hAAt z,
      HarmonicEstimate.lap3_inner_zero_of_div_curl_zero (hW_cd3.of_le (by norm_num)) hW_dc w_unit hy_mem,
      mul_zero]
  have hd1_le := abs_d1_two_zero_le_two_mul hu_cd3 (by norm_num : (0 : ℝ) < 1 / 8) hu_bound hu_lap
  have hd1_val : d1 u 2 0 = r * ⟪w_unit, (fderiv ℝ W x) e_dir⟫_ℝ := by
    rw [hu_def]
    unfold d1
    have hx0 : x + r • Q 0 = x := by simp
    have hW_diff0 : DifferentiableAt ℝ W (x + r • Q 0) :=
      ((hW_cd3.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).differentiable one_ne_zero) (x + r • Q 0)
    have haff0 : HasFDerivAt (fun z : Vec3 => x + r • Q z) (r • Q) 0 :=
      (Q.hasFDerivAt.const_smul r).const_add x
    have hfd_W : HasFDerivAt (fun z : Vec3 => W (x + r • Q z)) ((fderiv ℝ W x).comp (r • Q)) 0 := by
      have h := hW_diff0.hasFDerivAt.comp (0 : Vec3) haff0
      rwa [hx0] at h
    have hfd_u : HasFDerivAt (fun z : Vec3 => ⟪w_unit, W (x + r • Q z)⟫_ℝ)
        ((InnerProductSpace.toDual ℝ Vec3 w_unit).comp ((fderiv ℝ W x).comp (r • Q))) 0 :=
      (InnerProductSpace.toDual ℝ Vec3 w_unit).hasFDerivAt.comp 0 hfd_W
    change (fderiv ℝ (fun z : Vec3 => ⟪w_unit, W (x + r • Q z)⟫_ℝ) 0) (basisVec 2) = _
    rw [hfd_u.fderiv]
    simp only [ContinuousLinearMap.comp_apply, smul_apply, map_smul,
      InnerProductSpace.toDual_apply_apply, hQ_b2, smul_eq_mul]
  have hW_dir_le : ⟪w_unit, (fderiv ℝ W x) e_dir⟫_ℝ ≤ (3 / R) * M := by
    have h1 : r * ⟪w_unit, (fderiv ℝ W x) e_dir⟫_ℝ ≤ 2 * M := by
      rw [← hd1_val]; exact (le_abs_self _).trans hd1_le
    have h2 : r * ((3 / R) * M) = 2 * M := by
      rw [hr_def]
      have hR_ne : R ≠ 0 := hR.ne'
      field_simp [hR_ne]
    rw [← h2] at h1
    exact le_of_mul_le_mul_left h1 hr_pos
  have hdiff_le : |⟪w_unit, (fderiv ℝ V x) e_dir⟫_ℝ - ⟪w_unit, (fderiv ℝ W x) e_dir⟫_ℝ| ≤ δ := by
    rw [← inner_sub_right]
    calc
      |⟪w_unit, (fderiv ℝ V x) e_dir - (fderiv ℝ W x) e_dir⟫_ℝ| ≤
          ‖w_unit‖ * ‖(fderiv ℝ V x - fderiv ℝ W x) e_dir‖ := abs_real_inner_le_norm _ _
      _ ≤ 1 * (‖fderiv ℝ V x - fderiv ℝ W x‖ * ‖e_dir‖) := by
        rw [hw_norm]
        exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) zero_le_one
      _ = ‖fderiv ℝ W x - fderiv ℝ V x‖ := by rw [he_norm, mul_one, one_mul, norm_sub_rev]
      _ ≤ δ := hW_approx
  linarith [(abs_le.mp hdiff_le).2]

end
