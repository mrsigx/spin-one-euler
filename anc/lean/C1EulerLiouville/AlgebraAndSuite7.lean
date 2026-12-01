import C1EulerLiouville.Defs
import C1EulerLiouville.AnalyticBridge
import C1EulerLiouville.BridgeLemmas
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

open scoped InnerProductSpace Matrix NNReal ENNReal

noncomputable section

/-! ### Coordinate & Bilinear Differentiation Helpers -/

@[simp] private lemma ofFun3_ofLp (f : Fin 3 → ℝ) (i : Fin 3) : (ofFun3 f).ofLp i = f i := rfl
@[simp] private lemma toFun3_eq_ofLp (v : Vec3) : toFun3 v = v.ofLp := rfl
@[simp] private lemma e3_ofLp (i : Fin 3) : e3.ofLp i = if i = 2 then 1 else 0 := by
  fin_cases i <;> simp [e3, basisVec, stdBasis]

private lemma vec3_ext {u v : Vec3} (h : ∀ i : Fin 3, u.ofLp i = v.ofLp i) : u = v := by
  ext i
  exact h i

private lemma norm_sq_eq_sum3 (v : Vec3) : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

private lemma cross_axial_jac_inner (M : Mat3) (u δ : Vec3) :
    dotProduct (toFun3 u) (M *ᵥ toFun3 δ) =
      ⟪cross3 u (axialVec M) + ofFun3 (M *ᵥ toFun3 u), δ⟫_ℝ := by
  rw [inner_eq_dotProduct3]
  simp [cross3, axialVec, crossProduct, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

private lemma inner_self_cross3 (u ω : Vec3) : ⟪u, cross3 u ω⟫_ℝ = 0 := by
  rw [inner_eq_dotProduct3]
  simp [cross3, crossProduct, dotProduct, Fin.sum_univ_three]
  ring

private lemma hasFDerivAt_half_norm_sq {F : Vec3 → Vec3} {DF : Vec3 →L[ℝ] Vec3} {x : Vec3}
    (hF : HasFDerivAt F DF x) :
    HasFDerivAt (fun y : Vec3 => (1 / 2 : ℝ) * ‖F y‖ ^ 2)
      ((InnerProductSpace.toDual ℝ Vec3 (F x)).comp DF) x := by
  have heq : (fun y : Vec3 => (1 / 2 : ℝ) * ‖F y‖ ^ 2) =
      (fun y : Vec3 => (1 / 2 : ℝ) * ⟪F y, F y⟫_ℝ) := by
    ext y
    rw [real_inner_self_eq_norm_sq]
  rw [heq]
  have h_in := hF.inner ℝ hF
  have h_sc := h_in.const_mul (1 / 2 : ℝ)
  refine h_sc.congr_fderiv ?_
  ext δ
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    InnerProductSpace.toDual_apply_apply, fderivInnerCLM_apply, smul_apply, smul_eq_mul]
  rw [real_inner_comm (DF δ) (F x)]
  ring

/-! ### Frozen Exports 11–12: Drift-Head Identity (Eq. (8)) -/

theorem drift_head_grad_with_residual {a b : ℝ} {V : Vec3 → Vec3} {P : Vec3 → ℝ} {x : Vec3}
    (hV : DifferentiableAt ℝ V x) (hP : DifferentiableAt ℝ P x) :
    grad3 (driftHead a b V P) x =
      cross3 (drift b V x) (curl3 V x) - (a - b) • drift b V x + momRes a b V P x := by
  apply ext_inner_right ℝ
  intro δ
  rw [inner_grad3]
  set B : Vec3 → Vec3 := drift b V
  set DB : Vec3 →L[ℝ] Vec3 := b • ContinuousLinearMap.id ℝ Vec3 + fderiv ℝ V x
  have hB_fd : HasFDerivAt B DB x := by
    have heq : B = (fun y : Vec3 => b • y) + V := by ext y i; simp [B, drift]
    rw [heq]
    exact ((hasFDerivAt_id x).const_smul b).add hV.hasFDerivAt
  have h1 := hasFDerivAt_half_norm_sq hB_fd
  have h2 := hP.hasFDerivAt
  have h3_raw := (hasFDerivAt_half_norm_sq (hasFDerivAt_id x)).const_mul (a * b)
  have h3 : HasFDerivAt (fun y : Vec3 => (a * b / 2) * ‖y‖ ^ 2)
      ((a * b) • (InnerProductSpace.toDual ℝ Vec3 x).comp (ContinuousLinearMap.id ℝ Vec3)) x := by
    have heq : (fun y : Vec3 => (a * b / 2) * ‖y‖ ^ 2) =
        (fun y : Vec3 => (a * b) * ((1 / 2 : ℝ) * ‖id y‖ ^ 2)) := by
      ext y; simp; ring
    rw [heq]
    exact h3_raw
  have hdh : HasFDerivAt (driftHead a b V P)
      (((InnerProductSpace.toDual ℝ Vec3 (B x)).comp DB) + fderiv ℝ P x -
        (a * b) • (InnerProductSpace.toDual ℝ Vec3 x).comp (ContinuousLinearMap.id ℝ Vec3)) x := by
    have heq : driftHead a b V P =
        (fun y => (1 / 2 : ℝ) * ‖B y‖ ^ 2 + P y - (a * b / 2) * ‖y‖ ^ 2) := by
      ext y; unfold driftHead modifiedPressure B; ring
    rw [heq]
    exact (h1.add h2).sub h3
  rw [hdh.fderiv]
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul, DB]
  have h_dv_u : (fderiv ℝ V x) (B x) = ofFun3 (jac V x *ᵥ toFun3 (B x)) := by
    have hm := toFun3_apply_clm (fderiv ℝ V x) (B x)
    have hm' := congrArg ofFun3 hm
    rw [ofFun3_toFun3] at hm'
    exact hm'
  have h_inner_dv : ⟪B x, (fderiv ℝ V x) δ⟫_ℝ =
      ⟪cross3 (B x) (curl3 V x), δ⟫_ℝ + ⟪(fderiv ℝ V x) (B x), δ⟫_ℝ := by
    rw [← inner_add_left, inner_eq_dotProduct3 (B x) ((fderiv ℝ V x) δ), toFun3_apply_clm, h_dv_u]
    exact cross_axial_jac_inner (jac V x) (B x) δ
  have h_vx : V x = B x - b • x := by simp [B, drift]
  unfold momRes
  rw [← inner_grad3 P x δ, h_vx]
  change ⟪B x, b • δ + (fderiv ℝ V x) δ⟫_ℝ + ⟪grad3 P x, δ⟫_ℝ - a * b * ⟪x, δ⟫_ℝ =
    ⟪cross3 (B x) (curl3 V x) - (a - b) • B x +
      (a • (B x - b • x) + (fderiv ℝ V x) (B x) + grad3 P x), δ⟫_ℝ
  simp only [inner_add_right, inner_add_left, inner_sub_left, real_inner_smul_left,
    real_inner_smul_right]
  linarith [h_inner_dv]

theorem drift_head_gradient_identity {a b : ℝ} {V : Vec3 → Vec3} {P : Vec3 → ℝ} {x : Vec3}
    (hV : DifferentiableAt ℝ V x) (hP : DifferentiableAt ℝ P x) (hmom : momRes a b V P x = 0) :
    grad3 (driftHead a b V P) x = cross3 (drift b V x) (curl3 V x) - (a - b) • drift b V x ∧
    ⟪drift b V x, grad3 (driftHead a b V P) x⟫_ℝ = -(a - b) * ‖drift b V x‖ ^ 2 := by
  have hg := drift_head_grad_with_residual (a := a) (b := b) hV hP
  rw [hmom, add_zero] at hg
  refine ⟨hg, ?_⟩
  rw [hg, inner_sub_right, inner_self_cross3, real_inner_smul_right, real_inner_self_eq_norm_sq]
  ring

/-! ### Frozen Export 13: Liu Normalization Equivalence -/

private lemma grad3_smul (c : ℝ) (P : Vec3 → ℝ) (x : Vec3) :
    grad3 (c • P) x = c • grad3 P x := by
  apply ext_inner_right ℝ
  intro δ
  rw [inner_grad3, real_inner_smul_left, inner_grad3]
  by_cases hP : DifferentiableAt ℝ P x
  · have hcP : HasFDerivAt (c • P) (c • fderiv ℝ P x) x := hP.hasFDerivAt.const_smul c
    rw [hcP.fderiv, smul_apply, smul_eq_mul]
  · by_cases hc : c = 0
    · subst hc
      have h0 : ((0 : ℝ) • P) = fun _ => 0 := by ext y; simp
      rw [h0]
      simp
    · have hnd : ¬ DifferentiableAt ℝ (c • P) x := by
        intro hd
        apply hP
        have heq : P = c⁻¹ • (c • P) := by
          ext y; dsimp; rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
        rw [heq]
        exact hd.const_smul c⁻¹
      rw [fderiv_zero_of_not_differentiableAt hnd, fderiv_zero_of_not_differentiableAt hP]
      simp

private lemma div3_smul {c : ℝ} {V : Vec3 → Vec3} (hV : ContDiff ℝ 1 V) (x : Vec3) :
    div3 (c • V) x = c * div3 V x := by
  have hd : HasFDerivAt (c • V) (c • fderiv ℝ V x) x :=
    ((hV.differentiable one_ne_zero) x).hasFDerivAt.const_smul c
  unfold div3 jac fderivToMat3
  rw [hd.fderiv, ContinuousLinearMap.toLinearMap_smul, map_smul, Matrix.trace_smul, smul_eq_mul]

theorem liu_normalization_equiv {a b : ℝ} (hc : 0 < a + b) (V : Vec3 → Vec3) (P : Vec3 → ℝ) :
    ((b < a ∧ 0 < b) ↔ (0 < b / (a + b) ∧ b / (a + b) < (1 / 2 : ℝ))) ∧
    (ProfileSolution a b V P ↔
      LiuNormalizedSolution (b / (a + b)) ((a + b)⁻¹ • V) (((a + b) ^ 2)⁻¹ • P)) := by
  set c : ℝ := a + b
  have hc_ne : c ≠ 0 := ne_of_gt hc
  have hc2_ne : c ^ 2 ≠ 0 := pow_ne_zero 2 hc_ne
  have h1g : 1 - b / c = a / c := by
    rw [one_sub_div hc_ne]
    dsimp [c]
    ring
  have hdr : ∀ x : Vec3, (b / c) • x + (c⁻¹ • V) x = c⁻¹ • drift b V x := by
    intro x
    ext i
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, drift,
      div_eq_mul_inv, smul_eq_mul]
    ring
  have hscale : ∀ x : Vec3, (a / c) • c⁻¹ • V x + c⁻¹ • c⁻¹ • (fderiv ℝ V x) (drift b V x) +
      (c ^ 2)⁻¹ • grad3 P x = (c ^ 2)⁻¹ • momRes a b V P x := by
    intro x
    ext i
    unfold momRes
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      div_eq_mul_inv, sq, mul_inv]
    ring
  refine ⟨?_, ?_⟩
  · constructor
    · rintro ⟨hab, hb⟩
      refine ⟨div_pos hb hc, ?_⟩
      rw [div_lt_iff₀ hc]
      dsimp [c]
      linarith
    · rintro ⟨h1, h2⟩
      have hb : 0 < b := (div_pos_iff_of_pos_right hc).mp h1
      rw [div_lt_iff₀ hc] at h2
      dsimp [c] at h2
      exact ⟨by linarith, hb⟩
  · unfold ProfileSolution LiuNormalizedSolution
    constructor
    · rintro ⟨hV, hP, hdiv, hmom⟩
      refine ⟨hV.const_smul c⁻¹, hP.const_smul (c ^ 2)⁻¹, ?_, ?_⟩
      · intro x
        rw [div3_smul hV x, hdiv x, mul_zero]
      · intro x
        have hfd : fderiv ℝ (c⁻¹ • V) x = c⁻¹ • fderiv ℝ V x :=
          (((hV.differentiable one_ne_zero) x).hasFDerivAt.const_smul c⁻¹).fderiv
        rw [hfd, grad3_smul, h1g, hdr x]
        simp only [Pi.smul_apply, smul_apply, map_smul]
        rw [hscale x, hmom x, smul_zero]
    · rintro ⟨hU, hQ, hdivU, hmomU⟩
      have hV_eq : V = c • (c⁻¹ • V) := by
        ext x i; dsimp; rw [← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul]
      have hP_eq : P = (c ^ 2) • ((c ^ 2)⁻¹ • P) := by
        ext x; dsimp; rw [← mul_assoc, mul_inv_cancel₀ hc2_ne, one_mul]
      have hV : ContDiff ℝ 1 V := by rw [hV_eq]; exact hU.const_smul c
      have hP : ContDiff ℝ 1 P := by rw [hP_eq]; exact hQ.const_smul (c ^ 2)
      refine ⟨hV, hP, ?_, ?_⟩
      · intro x
        have hd := hdivU x
        rw [div3_smul hV x] at hd
        exact (mul_eq_zero.mp hd).resolve_left (inv_ne_zero hc_ne)
      · intro x
        have hm := hmomU x
        have hfd : fderiv ℝ (c⁻¹ • V) x = c⁻¹ • fderiv ℝ V x :=
          (((hV.differentiable one_ne_zero) x).hasFDerivAt.const_smul c⁻¹).fderiv
        rw [hfd, grad3_smul, h1g, hdr x] at hm
        simp only [Pi.smul_apply, smul_apply, map_smul] at hm
        rw [hscale x] at hm
        have hm' := congrArg (fun v : Vec3 => (c ^ 2) • v) hm
        simpa [smul_smul, mul_inv_cancel₀ hc2_ne] using hm'

/-! ### Linear-Control Calculus Infrastructure (Proposition 9 & Counterexample) -/

private def V_lin_clm (a b : ℝ) : Vec3 →L[ℝ] Vec3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
    (((Matrix.toLin' (H0_lin a b)).toContinuousLinearMap).comp
      (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap)

private lemma V_lin_eq_clm (a b : ℝ) (x : Vec3) : V_lin a b x = V_lin_clm a b x := rfl

private lemma contDiff_V_lin (a b : ℝ) : ContDiff ℝ 1 (V_lin a b) :=
  (V_lin_clm a b).contDiff

private lemma fderiv_V_lin (a b : ℝ) (x : Vec3) : fderiv ℝ (V_lin a b) x = V_lin_clm a b :=
  (V_lin_clm a b).fderiv

private lemma jac_V_lin (a b : ℝ) (x : Vec3) : jac (V_lin a b) x = H0_lin a b := by
  ext i j
  have hv := toFun3_apply_clm (fderiv ℝ (V_lin a b) x) (basisVec j)
  have h1 : (fderiv ℝ (V_lin a b) x) (basisVec j) = V_lin a b (basisVec j) := by
    rw [fderiv_V_lin, ← V_lin_eq_clm]
  rw [h1] at hv
  have h2 : toFun3 (V_lin a b (basisVec j)) = H0_lin a b *ᵥ toFun3 (basisVec j) := rfl
  have hb_vec : (basisVec j).ofLp = Pi.single j 1 := by
    ext k
    simp [basisVec, stdBasis, Pi.single_apply, eq_comm]
  have hi := congrFun (hv.symm.trans h2) i
  simp only [toFun3_eq_ofLp, hb_vec, Matrix.mulVec_single_one] at hi
  exact hi

private lemma H0_sq_add_smul (a b : ℝ) :
    H0_lin a b ^ 2 + (a + b) • H0_lin a b =
      Matrix.diagonal ![-a * b, -a * b, 2 * (a + b) ^ 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [H0_lin, D0_lin, sq, Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal] <;> ring

private lemma P_lin_formula (a b : ℝ) (x : Vec3) :
    P_lin a b x = (a * b / 2) * (x 0) ^ 2 + (a * b / 2) * (x 1) ^ 2 - (a + b) ^ 2 * (x 2) ^ 2 := by
  unfold P_lin
  rw [H0_sq_add_smul]
  simp [dotProduct, Matrix.mulVec, Matrix.diagonal, Fin.sum_univ_three]
  ring

private def coordCLM (i : Fin 3) : Vec3 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp
    (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap

private lemma coordCLM_apply (i : Fin 3) (y : Vec3) : coordCLM i y = y i := rfl

private lemma hasFDerivAt_coord (i : Fin 3) (x : Vec3) :
    HasFDerivAt (fun y : Vec3 => y i) (coordCLM i) x :=
  (coordCLM i).hasFDerivAt (x := x)

private lemma hasFDerivAt_P_lin (a b : ℝ) (x : Vec3) :
    HasFDerivAt (P_lin a b)
      (InnerProductSpace.toDual ℝ Vec3
        (ofFun3 ![a * b * x 0, a * b * x 1, -2 * (a + b) ^ 2 * x 2])) x := by
  have heq : P_lin a b = fun y : Vec3 =>
      (a * b / 2) * (y 0) ^ 2 + (a * b / 2) * (y 1) ^ 2 - (a + b) ^ 2 * (y 2) ^ 2 :=
    funext (P_lin_formula a b)
  rw [heq]
  have h0 := (((hasFDerivAt_coord 0 x).pow 2).const_mul (a * b / 2))
  have h1 := (((hasFDerivAt_coord 1 x).pow 2).const_mul (a * b / 2))
  have h2 := (((hasFDerivAt_coord 2 x).pow 2).const_mul ((a + b) ^ 2))
  refine ((h0.add h1).sub h2).congr_fderiv ?_
  ext δ
  rw [InnerProductSpace.toDual_apply_apply, inner_eq_dotProduct3]
  simp [coordCLM_apply, dotProduct, Fin.sum_univ_three]
  ring

private lemma contDiff_P_lin (a b : ℝ) : ContDiff ℝ 1 (P_lin a b) := by
  have heq : P_lin a b = fun y : Vec3 =>
      (a * b / 2) * (y 0) ^ 2 + (a * b / 2) * (y 1) ^ 2 - (a + b) ^ 2 * (y 2) ^ 2 :=
    funext (P_lin_formula a b)
  rw [heq]
  have hc : ∀ i : Fin 3, ContDiff ℝ 1 (fun y : Vec3 => y i) :=
    fun i => (coordCLM i).contDiff
  exact ((contDiff_const.mul ((hc 0).pow 2)).add (contDiff_const.mul ((hc 1).pow 2))).sub
    (contDiff_const.mul ((hc 2).pow 2))

private lemma grad3_P_lin (a b : ℝ) (x : Vec3) :
    grad3 (P_lin a b) x = ofFun3 ![a * b * x 0, a * b * x 1, -2 * (a + b) ^ 2 * x 2] := by
  unfold grad3
  rw [(hasFDerivAt_P_lin a b x).fderiv, LinearIsometryEquiv.symm_apply_apply]

private lemma profileSolution_lin (a b : ℝ) :
    ProfileSolution a b (V_lin a b) (P_lin a b) := by
  refine ⟨contDiff_V_lin a b, contDiff_P_lin a b, ?_, ?_⟩
  · intro x
    unfold div3
    rw [jac_V_lin]
    simp [Matrix.trace, Fin.sum_univ_three, H0_lin, D0_lin]
    ring
  · intro x
    apply vec3_ext
    intro i
    unfold momRes
    rw [fderiv_V_lin, ← V_lin_eq_clm, grad3_P_lin]
    fin_cases i <;>
      simp [V_lin, H0_lin, D0_lin, drift, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-! ### Frozen Exports 14–18: Counterexamples & Proposition 9 -/

theorem unmodified_head_counterexample :
    ∃ (V : Vec3 → Vec3) (P : Vec3 → ℝ) (x_pos x_neg : Vec3),
      ProfileSolution (5 / 9 : ℝ) (4 / 9 : ℝ) V P ∧
      0 < ⟪drift (4 / 9 : ℝ) V x_pos, grad3 (unmodifiedHead V P) x_pos⟫_ℝ ∧
      ⟪drift (4 / 9 : ℝ) V x_neg, grad3 (unmodifiedHead V P) x_neg⟫_ℝ < 0 := by
  set V := V_lin (5 / 9 : ℝ) (4 / 9 : ℝ)
  set P := P_lin (5 / 9 : ℝ) (4 / 9 : ℝ)
  have hfd : ∀ x : Vec3, ⟪drift (4 / 9 : ℝ) V x, grad3 (unmodifiedHead V P) x⟫_ℝ =
      ⟪V x, V (drift (4 / 9 : ℝ) V x)⟫_ℝ +
        ⟪grad3 P x, drift (4 / 9 : ℝ) V x⟫_ℝ := by
    intro x
    rw [real_inner_comm, inner_grad3]
    have h1 := hasFDerivAt_half_norm_sq ((V_lin_clm (5 / 9) (4 / 9)).hasFDerivAt (x := x))
    have h2 := ((contDiff_P_lin (5 / 9) (4 / 9)).differentiable one_ne_zero x).hasFDerivAt
    have hu : HasFDerivAt (unmodifiedHead V P)
        (((InnerProductSpace.toDual ℝ Vec3 (V x)).comp (V_lin_clm (5 / 9) (4 / 9))) + fderiv ℝ P x) x :=
      h1.add h2
    rw [hu.fderiv, add_apply, ContinuousLinearMap.comp_apply,
      InnerProductSpace.toDual_apply_apply, ← inner_grad3, ← V_lin_eq_clm]
  refine ⟨V, P, ofFun3 ![10, 1, 0], ofFun3 ![0, 0, 1], profileSolution_lin _ _, ?_, ?_⟩
  · rw [hfd, grad3_P_lin]
    simp [V, V_lin, H0_lin, D0_lin, drift, inner_eq_dotProduct3, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
    norm_num
  · rw [hfd, grad3_P_lin]
    simp [V, V_lin, H0_lin, D0_lin, drift, inner_eq_dotProduct3, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
    norm_num

theorem elgindi_outside_scope :
    ((-1 / 10 : ℝ) + (11 / 10 : ℝ) = 1) ∧
    ((-1 / 10 : ℝ) - (11 / 10 : ℝ) = -(6 / 5 : ℝ)) ∧
    ¬((0 : ℝ) < (11 / 10 : ℝ) ∧ (11 / 10 : ℝ) < (-1 / 10 : ℝ)) := by
  norm_num

theorem linear_control_all_ab {a b : ℝ} (hb : 0 < b) (hab : b < a) :
    Matrix.trace (H0_lin a b) = 0 ∧
    (H0_lin a b ^ 2 + (a + b) • H0_lin a b =
      Matrix.diagonal ![-a * b, -a * b, 2 * (a + b) ^ 2]) ∧
    ProfileSolution a b (V_lin a b) (P_lin a b) ∧
    (∀ x : Vec3, curl3 (V_lin a b) x = -e3) ∧
    (D0_lin a b *ᵥ toFun3 (-e3) = (a + 2 * b) • toFun3 (-e3)) ∧
    (∀ p : Vec3, drift b (V_lin a b) p = 0 ↔ p 1 = 0 ∧ p 2 = 0) ∧
    (∀ p : Vec3, drift b (V_lin a b) p = 0 → IsBadEquilibrium b (V_lin a b) p) ∧
    cof3 (D0_lin a b) 1 0 = -(a + 2 * b) ∧
    (∀ x : Vec3, driftHead a b (V_lin a b) (P_lin a b) x =
      (1 / 2 : ℝ) * ((1 + (a - b) ^ 2) * (x 1) ^ 2 - (a - b) * (a + 2 * b) * (x 2) ^ 2)) := by
  refine ⟨?_, H0_sq_add_smul a b, profileSolution_lin a b, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Matrix.trace, Fin.sum_univ_three, H0_lin, D0_lin]; ring
  · intro x
    unfold curl3
    rw [jac_V_lin]
    apply vec3_ext
    intro i
    fin_cases i <;> simp [axialVec, H0_lin, D0_lin]
  · ext i
    fin_cases i <;> simp [D0_lin, Matrix.mulVec, dotProduct]
  · intro p
    have hk_pos : a + 2 * b ≠ 0 := by linarith
    constructor
    · intro hp
      have h0 : (drift b (V_lin a b) p).ofLp 0 = 0 := by rw [hp]; rfl
      have h2 : (drift b (V_lin a b) p).ofLp 2 = 0 := by rw [hp]; rfl
      simp [drift, V_lin, H0_lin, D0_lin, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h2
      have hp1 : p 1 = 0 := by linarith
      have hp2 : p 2 = 0 :=
        (mul_eq_zero.mp (by linarith : (a + 2 * b) * p.ofLp 2 = 0)).resolve_left hk_pos
      exact ⟨hp1, hp2⟩
    · rintro ⟨hp1, hp2⟩
      have hp1' : p.ofLp 1 = 0 := hp1
      have hp2' : p.ofLp 2 = 0 := hp2
      apply vec3_ext
      intro i
      fin_cases i <;>
        simp [drift, V_lin, H0_lin, D0_lin, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          hp1', hp2']
  · intro p hp
    refine ⟨hp, e3, ?_, ?_⟩
    · intro he3
      have h2 : e3.ofLp 2 = 0 := by rw [he3]; rfl
      simp at h2
    · have hjac_dr : jac (drift b (V_lin a b)) p = D0_lin a b := by
        have h_eq : drift b (V_lin a b) = (fun x => b • x) + V_lin a b := by ext x i; simp [drift]
        unfold jac fderivToMat3
        have hf : fderiv ℝ (drift b (V_lin a b)) p = b • ContinuousLinearMap.id ℝ Vec3 + V_lin_clm a b := by
          rw [h_eq]
          exact (((hasFDerivAt_id p).const_smul b).add ((V_lin_clm a b).hasFDerivAt (x := p))).fderiv
        have hid_mat : LinearMap.toMatrix stdBasis.toBasis stdBasis.toBasis
            (ContinuousLinearMap.id ℝ Vec3).toLinearMap = (1 : Mat3) :=
          LinearMap.toMatrix_id stdBasis.toBasis
        have hv_mat : fderivToMat3 (V_lin_clm a b) = H0_lin a b := by
          rw [← fderiv_V_lin a b p]; exact jac_V_lin a b p
        rw [hf, ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
          map_add, map_smul, hid_mat]
        change b • (1 : Mat3) + fderivToMat3 (V_lin_clm a b) = D0_lin a b
        rw [hv_mat]
        ext i j
        fin_cases i <;> fin_cases j <;> (simp [H0_lin, D0_lin]; try ring)
      rw [hjac_dr, norm_sq_eq_sum3, inner_eq_dotProduct3]
      change 3 * b * ((e3.ofLp 0) ^ 2 + (e3.ofLp 1) ^ 2 + (e3.ofLp 2) ^ 2) <
        dotProduct e3.ofLp ((symPart (D0_lin a b) *ᵥ e3.ofLp))
      simp [symPart, D0_lin, Matrix.mulVec, dotProduct]
      linarith
  · simp [cof3, Matrix.adjugate_fin_three, D0_lin]
  · intro x
    unfold driftHead modifiedPressure
    rw [norm_sq_eq_sum3 (drift b (V_lin a b) x), norm_sq_eq_sum3 x, P_lin_formula]
    change 1 / 2 * (((drift b (V_lin a b) x).ofLp 0) ^ 2 + ((drift b (V_lin a b) x).ofLp 1) ^ 2 +
        ((drift b (V_lin a b) x).ofLp 2) ^ 2) +
      ((a * b / 2) * (x.ofLp 0) ^ 2 + (a * b / 2) * (x.ofLp 1) ^ 2 - (a + b) ^ 2 * (x.ofLp 2) ^ 2 -
        a * b / 2 * ((x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 + (x.ofLp 2) ^ 2)) =
      1 / 2 * ((1 + (a - b) ^ 2) * (x.ofLp 1) ^ 2 - (a - b) * (a + 2 * b) * (x.ofLp 2) ^ 2)
    simp [drift, V_lin, H0_lin, D0_lin, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring

theorem linear_control_bounded_backward_iff {a b : ℝ} (hb : 0 < b) (hab : b < a) (x : Vec3) :
    z_lin a b x 0 = x ∧
    (∀ t : ℝ, HasDerivAt (z_lin a b x) (-drift b (V_lin a b) (z_lin a b x t)) t) ∧
    (∀ flow : CompleteC1Flow (drift b (V_lin a b)), ∀ t : ℝ, backwardOrbit flow x t = z_lin a b x t) ∧
    (Bornology.IsBounded (z_lin a b x '' Set.Ici 0) ↔ x 1 = 0) := by
  have hd_ne : a - b ≠ 0 := by linarith
  have h0 : z_lin a b x 0 = x := by
    apply vec3_ext
    intro i
    fin_cases i <;> simp [z_lin]
  have hderiv : ∀ t : ℝ, HasDerivAt (z_lin a b x) (-drift b (V_lin a b) (z_lin a b x t)) t := by
    intro t
    set c0 : ℝ → ℝ := fun s => x 0 - (1 / (a - b)) * (Real.exp ((a - b) * s) - 1) * x 1
    set c1 : ℝ → ℝ := fun s => Real.exp ((a - b) * s) * x 1
    set c2 : ℝ → ℝ := fun s => Real.exp (-(a + 2 * b) * s) * x 2
    have hc0 : HasDerivAt c0 (-Real.exp ((a - b) * t) * x 1) t := by
      have hexp : HasDerivAt (fun s => Real.exp ((a - b) * s))
          (Real.exp ((a - b) * t) * ((a - b) * 1)) t :=
        ((hasDerivAt_id t).const_mul (a - b)).exp
      have hsub := ((hexp.sub_const 1).const_mul (1 / (a - b))).mul_const (x 1)
      have htot := (hasDerivAt_const t (x 0)).sub hsub
      refine htot.congr_deriv ?_
      field_simp [hd_ne]
      ring
    have hc1 : HasDerivAt c1 ((a - b) * Real.exp ((a - b) * t) * x 1) t := by
      have hexp : HasDerivAt (fun s => Real.exp ((a - b) * s))
          (Real.exp ((a - b) * t) * ((a - b) * 1)) t :=
        ((hasDerivAt_id t).const_mul (a - b)).exp
      refine (hexp.mul_const (x 1)).congr_deriv ?_
      ring
    have hc2 : HasDerivAt c2 (-(a + 2 * b) * Real.exp (-(a + 2 * b) * t) * x 2) t := by
      have hexp : HasDerivAt (fun s => Real.exp (-(a + 2 * b) * s))
          (Real.exp (-(a + 2 * b) * t) * (-(a + 2 * b) * 1)) t :=
        ((hasDerivAt_id t).const_mul (-(a + 2 * b))).exp
      refine (hexp.mul_const (x 2)).congr_deriv ?_
      ring
    have hpi : HasDerivAt (fun s : ℝ => ![c0 s, c1 s, c2 s])
        ![-Real.exp ((a - b) * t) * x 1,
          (a - b) * Real.exp ((a - b) * t) * x 1,
          -(a + 2 * b) * Real.exp (-(a + 2 * b) * t) * x 2] t := by
      rw [hasDerivAt_pi]
      intro i
      fin_cases i
      · exact hc0
      · exact hc1
      · exact hc2
    have heuc := ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt
      (x := ![c0 t, c1 t, c2 t])).comp_hasDerivAt t hpi
    refine heuc.congr_deriv ?_
    apply vec3_ext
    intro i
    fin_cases i <;>
      simp [z_lin, drift, V_lin, H0_lin, D0_lin, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  refine ⟨h0, hderiv, ?_, ?_⟩
  · intro flow t
    set L_dr : Vec3 →L[ℝ] Vec3 := b • ContinuousLinearMap.id ℝ Vec3 + V_lin_clm a b
    have hdr_eq : (fun y : Vec3 => -drift b (V_lin a b) y) = ⇑(-L_dr) := by
      ext y i; simp [L_dr, drift, V_lin_eq_clm]
    have hlip : LipschitzWith ‖-L_dr‖₊ (fun y : Vec3 => -drift b (V_lin a b) y) := by
      rw [hdr_eq]
      exact (-L_dr).lipschitz
    have hflow_deriv : ∀ s : ℝ, HasDerivAt (backwardOrbit flow x)
        (-drift b (V_lin a b) (backwardOrbit flow x s)) s := by
      intro s
      unfold backwardOrbit
      have hc := (flow.h_ode (-s) x).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_neg s)
      exact hc.congr_deriv (by simp)
    have heq : backwardOrbit flow x = z_lin a b x :=
      ODE_solution_unique_univ
        (v := fun _ y => -drift b (V_lin a b) y)
        (s := fun _ => Set.univ)
        (K := ‖-L_dr‖₊) (t₀ := 0)
        (fun _ => hlip.lipschitzOnWith)
        (fun s => ⟨hflow_deriv s, trivial⟩)
        (fun s => ⟨hderiv s, trivial⟩)
        (by simp [backwardOrbit, flow.h_zero, h0])
    exact congrFun heq t
  · constructor
    · intro hbdd
      by_contra hx1
      rw [Metric.isBounded_iff_subset_closedBall (0 : Vec3)] at hbdd
      rcases hbdd with ⟨R, hR⟩
      have hab_pos : 0 < a - b := by linarith
      have hx1_pos : 0 < |x 1| := abs_pos.mpr hx1
      set T_big : ℝ := max 0 ((Real.log ((max R 0 + 1) / |x 1|)) / (a - b))
      have hT_nn : 0 ≤ T_big := le_max_left _ _
      have hmem : z_lin a b x T_big ∈ Metric.closedBall (0 : Vec3) R :=
        hR ⟨T_big, hT_nn, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hmem
      have hcoord_le : |(z_lin a b x T_big) 1| ≤ ‖z_lin a b x T_big‖ := by
        have hsq := norm_sq_eq_sum3 (z_lin a b x T_big)
        have hnn0 : 0 ≤ ((z_lin a b x T_big) 0) ^ 2 := sq_nonneg _
        have hnn2 : 0 ≤ ((z_lin a b x T_big) 2) ^ 2 := sq_nonneg _
        have hle_sq : ((z_lin a b x T_big) 1) ^ 2 ≤ ‖z_lin a b x T_big‖ ^ 2 := by linarith
        exact abs_le_of_sq_le_sq hle_sq (norm_nonneg _)
      have hz1 : |(z_lin a b x T_big) 1| = Real.exp ((a - b) * T_big) * |x 1| := by
        have hc1 : (z_lin a b x T_big) 1 = Real.exp ((a - b) * T_big) * x 1 := rfl
        rw [hc1, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hlog_le : Real.log ((max R 0 + 1) / |x 1|) ≤ (a - b) * T_big := by
        have := le_max_right (0 : ℝ) ((Real.log ((max R 0 + 1) / |x 1|)) / (a - b))
        have hm := mul_le_mul_of_nonneg_left this hab_pos.le
        rwa [mul_div_cancel₀ _ hab_pos.ne'] at hm
      have hexp_ge : (max R 0 + 1) / |x 1| ≤ Real.exp ((a - b) * T_big) := by
        have hnum_pos : 0 < (max R 0 + 1) / |x 1| := div_pos (by positivity) hx1_pos
        rw [← Real.exp_log hnum_pos]
        exact Real.exp_le_exp.mpr hlog_le
      have hprod_ge : max R 0 + 1 ≤ Real.exp ((a - b) * T_big) * |x 1| :=
        (div_le_iff₀ hx1_pos).mp hexp_ge
      have hR_le : R ≤ max R 0 := le_max_left R 0
      linarith [hcoord_le, hz1, hmem, hprod_ge, hR_le]
    · intro hx1
      have hx1' : x.ofLp 1 = 0 := hx1
      rw [Metric.isBounded_iff_subset_closedBall (0 : Vec3)]
      refine ⟨|x 0| + |x 2| + 1, ?_⟩
      rintro _ ⟨t, ht : 0 ≤ t, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hz0 : (z_lin a b x t) 0 = x 0 := by simp [z_lin, hx1']
      have hz1 : (z_lin a b x t) 1 = 0 := by simp [z_lin, hx1']
      have hz2 : |(z_lin a b x t) 2| ≤ |x 2| := by
        have hc2 : (z_lin a b x t) 2 = Real.exp (-(a + 2 * b) * t) * x 2 := rfl
        rw [hc2, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hexp_le : Real.exp (-(a + 2 * b) * t) ≤ 1 := by
          rw [← Real.exp_zero]
          apply Real.exp_le_exp.mpr
          nlinarith
        exact mul_le_of_le_one_left (abs_nonneg _) hexp_le
      have h2_sq : ((z_lin a b x t) 2) ^ 2 ≤ |x 2| ^ 2 := by
        rw [← sq_abs ((z_lin a b x t) 2)]
        exact sq_le_sq' (by linarith [abs_nonneg ((z_lin a b x t) 2)]) hz2
      have hsq : ‖z_lin a b x t‖ ^ 2 ≤ (|x 0| + |x 2| + 1) ^ 2 := by
        rw [norm_sq_eq_sum3, hz0, hz1]
        have h0_sq : (x 0) ^ 2 = |x 0| ^ 2 := (sq_abs _).symm
        nlinarith [abs_nonneg (x 0), abs_nonneg (x 2)]
      nlinarith [norm_nonneg (z_lin a b x t), abs_nonneg (x 0), abs_nonneg (x 2)]

theorem linear_control_5_9_4_9 :
    ProfileSolution (5 / 9 : ℝ) (4 / 9 : ℝ) (V_lin (5 / 9) (4 / 9)) (P_lin (5 / 9) (4 / 9)) ∧
    (H0_lin (5 / 9) (4 / 9) ^ 2 + H0_lin (5 / 9) (4 / 9) =
      Matrix.diagonal ![-(20 / 81 : ℝ), -(20 / 81 : ℝ), 2]) ∧
    cof3 (D0_lin (5 / 9) (4 / 9)) 1 0 = -(13 / 9 : ℝ) ∧
    (∀ x : Vec3, driftHead (5 / 9) (4 / 9) (V_lin (5 / 9) (4 / 9)) (P_lin (5 / 9) (4 / 9)) x =
      (1 / 2 : ℝ) * ((82 / 81 : ℝ) * (x 1) ^ 2 - (13 / 81 : ℝ) * (x 2) ^ 2)) := by
  have hall := linear_control_all_ab (a := (5 / 9 : ℝ)) (b := (4 / 9 : ℝ)) (by norm_num) (by norm_num)
  rcases hall with ⟨_, hdiag, hsol, _, _, _, _, hcof, hdh⟩
  refine ⟨hsol, ?_, ?_, ?_⟩
  · have h1 : ((5 / 9 : ℝ) + (4 / 9 : ℝ)) = 1 := by norm_num
    rw [h1, one_smul] at hdiag
    rw [hdiag]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal] <;> norm_num
  · rw [hcof]; norm_num
  · intro x
    rw [hdh x]
    ring

/-! ### Frozen Exports 19–24: Cofactor Identity & Suite 7 Checks 7.1–7.3 -/

theorem cofactor_transpose_and_cross (D : Mat3) (u v : Vec3) :
    Dᵀ * cof3 D = (Matrix.det D) • (1 : Mat3) ∧
    cross3 (ofFun3 (D *ᵥ toFun3 u)) (ofFun3 (D *ᵥ toFun3 v)) =
      ofFun3 (cof3 D *ᵥ toFun3 (cross3 u v)) := by
  refine ⟨?_, ?_⟩
  · unfold cof3
    rw [← Matrix.transpose_mul, Matrix.adjugate_mul, Matrix.transpose_smul, Matrix.transpose_one]
  · apply vec3_ext
    intro i
    fin_cases i <;>
      simp [cross3, cof3, crossProduct, Matrix.adjugate_fin_three,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

theorem suite7_check_7_1_universal :
    ((5 / 9 : ℝ) - (4 / 9 : ℝ) = (1 / 9 : ℝ)) ∧
    (3 * (4 / 9 : ℝ) = (4 / 3 : ℝ)) ∧
    ((5 / 9 : ℝ) + 2 * (4 / 9 : ℝ) = (13 / 9 : ℝ)) ∧
    ((5 / 9 : ℝ) + (4 / 9 : ℝ) = 1) ∧
    ((4 / 9 : ℝ) / ((5 / 9 : ℝ) + (4 / 9 : ℝ)) = (4 / 9 : ℝ)) := by
  norm_num

theorem suite7_check_7_2_universal {a b : ℝ} (hb : 0 < b) (hab : b < a) :
    Matrix.trace (H0_lin a b) = 0 ∧
    (H0_lin a b ^ 2 + (a + b) • H0_lin a b).IsSymm := by
  have hall := linear_control_all_ab hb hab
  refine ⟨hall.1, ?_⟩
  rw [hall.2.1]
  exact Matrix.isSymm_diagonal _

theorem suite7_check_7_2_concrete_5_9_4_9 :
    cof3 (D0_lin (5 / 9) (4 / 9)) 1 0 = -(13 / 9 : ℝ) ∧
    (∀ x : Vec3, curl3 (V_lin (5 / 9) (4 / 9)) x = -e3) := by
  have hall := linear_control_all_ab (a := (5 / 9 : ℝ)) (b := (4 / 9 : ℝ)) (by norm_num) (by norm_num)
  refine ⟨?_, hall.2.2.2.1⟩
  rw [hall.2.2.2.2.2.2.2.1]
  norm_num

theorem suite7_check_7_2b_universal_and_concrete {a b : ℝ} (hb : 0 < b) (hab : b < a) :
    cof3 (D0_lin a b) 1 0 = -(a + 2 * b) ∧
    cof3 (D0_lin (5 / 9) (4 / 9)) 1 0 = -(13 / 9 : ℝ) := by
  have hall := linear_control_all_ab hb hab
  exact ⟨hall.2.2.2.2.2.2.2.1, suite7_check_7_2_concrete_5_9_4_9.1⟩

theorem suite7_check_7_3_cofactor_and_neg_control :
    (∀ (D : Mat3) (u v : Vec3), Dᵀ * cof3 D = (Matrix.det D) • (1 : Mat3) ∧
      cross3 (ofFun3 (D *ᵥ toFun3 u)) (ofFun3 (D *ᵥ toFun3 v)) =
        ofFun3 (cof3 D *ᵥ toFun3 (cross3 u v))) ∧
    Matrix.det ((2 : ℝ) • (1 : Mat3)) = 8 ∧
    cof3 ((2 : ℝ) • (1 : Mat3)) ≠ (((2 : ℝ) • (1 : Mat3))⁻¹)ᵀ := by
  refine ⟨cofactor_transpose_and_cross, ?_, ?_⟩
  · rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one]
    norm_num
  · intro heq
    have h00 := congrArg (fun M : Mat3 => M 0 0) heq
    have hdet : Matrix.det ((2 : ℝ) • (1 : Mat3)) = 8 := by
      rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one]; norm_num
    simp [cof3, Matrix.inv_def, hdet, Matrix.adjugate_fin_three] at h00

end
