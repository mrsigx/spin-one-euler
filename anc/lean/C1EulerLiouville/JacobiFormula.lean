import C1EulerLiouville.Defs
import C1EulerLiouville.AnalyticBridge
import C1EulerLiouville.BridgeLemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

open scoped InnerProductSpace Matrix

noncomputable section

namespace JacobiFormula

/-- Divergence of `drift b V` equals `3 * b` when `div3 V = 0`. -/
theorem div3_drift_eq {b : ℝ} {V : Vec3 → Vec3} (hV : ContDiff ℝ 1 V)
    (hdiv : ∀ x, div3 V x = 0) (x : Vec3) :
    div3 (drift b V) x = 3 * b := by
  have hd : HasFDerivAt (drift b V) (b • ContinuousLinearMap.id ℝ Vec3 + fderiv ℝ V x) x := by
    have heq : drift b V = (fun y : Vec3 => b • y) + V := by ext y i; simp [drift]
    rw [heq]
    exact ((hasFDerivAt_id x).const_smul b).add ((hV.differentiable one_ne_zero x).hasFDerivAt)
  unfold div3 jac fderivToMat3
  rw [hd.fderiv]
  have hlin : (b • ContinuousLinearMap.id ℝ Vec3 + fderiv ℝ V x).toLinearMap =
      b • LinearMap.id + (fderiv ℝ V x).toLinearMap := rfl
  rw [hlin, map_add, map_smul, LinearMap.toMatrix_id, Matrix.trace_add, Matrix.trace_smul,
    Matrix.trace_one, Fintype.card_fin]
  have hdivx : Matrix.trace ((LinearMap.toMatrix stdBasis.toBasis stdBasis.toBasis)
      (fderiv ℝ V x).toLinearMap) = 0 := hdiv x
  rw [hdivx]
  simp [mul_comm]

/-- Entrywise representation of `fderivToMat3 L`. -/
theorem fderivToMat3_apply (L : Vec3 →L[ℝ] Vec3) (i j : Fin 3) :
    fderivToMat3 L i j = ⟪basisVec i, L (basisVec j)⟫_ℝ := by
  have hm := toFun3_apply_clm L (basisVec j)
  have h_ij : (toFun3 (L (basisVec j))) i = (fderivToMat3 L *ᵥ toFun3 (basisVec j)) i :=
    congrFun hm i
  have hb : ∀ k : Fin 3, toFun3 (basisVec j) k = if k = j then 1 else 0 := by
    intro k
    fin_cases j <;> fin_cases k <;> simp [toFun3, basisVec, stdBasis]
  have hmul : (fderivToMat3 L *ᵥ toFun3 (basisVec j)) i = fderivToMat3 L i j := by
    simp [Matrix.mulVec, dotProduct, hb]
  have h_inner : ⟪basisVec i, L (basisVec j)⟫_ℝ = (toFun3 (L (basisVec j))) i := by
    rw [inner_eq_dotProduct3]
    have hbi : ∀ k : Fin 3, toFun3 (basisVec i) k = if k = i then 1 else 0 := by
      intro k
      fin_cases i <;> fin_cases k <;> simp [toFun3, basisVec, stdBasis]
    simp [dotProduct, hbi]
  linarith

/-- Differentiating `t ↦ jac (flow.Φ t) x` entrywise along a `CompleteC1Flow`. -/
theorem hasDerivAt_jac_flow_entry {B : Vec3 → Vec3} (flow : CompleteC1Flow B)
    (x : Vec3) (t : ℝ) (i j : Fin 3) :
    HasDerivAt (fun s => jac (flow.Φ s) x i j)
      ((jac B (flow.Φ t x) * jac (flow.Φ t) x) i j) t := by
  have heq_fn : (fun s => jac (flow.Φ s) x i j) =
      (fun s => ⟪basisVec i, (fderiv ℝ (flow.Φ s) x) (basisVec j)⟫_ℝ) := by
    ext s
    exact fderivToMat3_apply (fderiv ℝ (flow.Φ s) x) i j
  rw [heq_fn]
  have hvar := (flow.h_var_ode t x).clm_apply (hasDerivAt_const t (basisVec j))
  have hvar' : HasDerivAt (fun s => (fderiv ℝ (flow.Φ s) x) (basisVec j))
      ((fderiv ℝ B (flow.Φ t x)) ((fderiv ℝ (flow.Φ t) x) (basisVec j))) t := by
    simpa using hvar
  have h_in := (hasDerivAt_const t (basisVec i)).inner ℝ hvar'
  refine h_in.congr_deriv ?_
  rw [inner_zero_left, add_zero]
  have hcomp : ((fderiv ℝ B (flow.Φ t x)).comp (fderiv ℝ (flow.Φ t) x)) (basisVec j) =
      (fderiv ℝ B (flow.Φ t x)) ((fderiv ℝ (flow.Φ t) x) (basisVec j)) := rfl
  rw [← hcomp, ← fderivToMat3_apply]
  unfold jac fderivToMat3
  have hmul_mat : (LinearMap.toMatrix stdBasis.toBasis stdBasis.toBasis)
      ((fderiv ℝ B (flow.Φ t x)).comp (fderiv ℝ (flow.Φ t) x)).toLinearMap =
      (LinearMap.toMatrix stdBasis.toBasis stdBasis.toBasis) (fderiv ℝ B (flow.Φ t x)).toLinearMap *
        (LinearMap.toMatrix stdBasis.toBasis stdBasis.toBasis) (fderiv ℝ (flow.Φ t) x).toLinearMap :=
    LinearMap.toMatrix_comp stdBasis.toBasis stdBasis.toBasis stdBasis.toBasis _ _
  rw [hmul_mat]

/-- `3 × 3` Jacobi derivative formula along a `CompleteC1Flow`:
`(d/dt) det (jac (flow.Φ t) x) = div3 B (flow.Φ t x) * det (jac (flow.Φ t) x)`. -/
theorem hasDerivAt_det_jac_flow {B : Vec3 → Vec3} (flow : CompleteC1Flow B) (x : Vec3) (t : ℝ) :
    HasDerivAt (fun s => Matrix.det (jac (flow.Φ s) x))
      (div3 B (flow.Φ t x) * Matrix.det (jac (flow.Φ t) x)) t := by
  set F : ℝ → Mat3 := fun s => jac (flow.Φ s) x
  set A : Mat3 := jac B (flow.Φ t x)
  have heq : (fun s => Matrix.det (F s)) = fun s =>
      F s 0 0 * (F s 1 1 * F s 2 2 - F s 1 2 * F s 2 1) -
      F s 0 1 * (F s 1 0 * F s 2 2 - F s 1 2 * F s 2 0) +
      F s 0 2 * (F s 1 0 * F s 2 1 - F s 1 1 * F s 2 0) := by
    ext s
    rw [Matrix.det_fin_three (F s)]
    ring
  rw [heq]
  have hd : ∀ i j : Fin 3, HasDerivAt (fun s => F s i j) ((A * F t) i j) t :=
    fun i j => hasDerivAt_jac_flow_entry flow x t i j
  have h_poly :=
    (((hd 0 0).mul (((hd 1 1).mul (hd 2 2)).sub ((hd 1 2).mul (hd 2 1)))).sub
      ((hd 0 1).mul (((hd 1 0).mul (hd 2 2)).sub ((hd 1 2).mul (hd 2 0))))).add
      ((hd 0 2).mul (((hd 1 0).mul (hd 2 1)).sub ((hd 1 1).mul (hd 2 0))))
  refine h_poly.congr_deriv ?_
  unfold div3
  change _ = Matrix.trace A * Matrix.det (F t)
  rw [Matrix.det_fin_three (F t)]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three, Pi.sub_apply,
    Pi.mul_apply]
  ring

/-- Liouville–Jacobi identity for `drift b V`: `det (jac (flow.Φ t) x) = exp ((3 * b) * t)`. -/
theorem det_jac_flow_eq_exp {b : ℝ} {V : Vec3 → Vec3} (hV : ContDiff ℝ 1 V)
    (hdiv : ∀ y, div3 V y = 0) (flow : CompleteC1Flow (drift b V)) (x : Vec3) (t : ℝ) :
    Matrix.det (jac (flow.Φ t) x) = Real.exp ((3 * b) * t) := by
  set g : ℝ → ℝ := fun s => Matrix.det (jac (flow.Φ s) x) * Real.exp (-(3 * b) * s)
  have hg_deriv : ∀ s : ℝ, HasDerivAt g 0 s := by
    intro s
    have hd1 := hasDerivAt_det_jac_flow flow x s
    rw [div3_drift_eq hV hdiv (flow.Φ s x)] at hd1
    have hlin : HasDerivAt (fun τ : ℝ => -(3 * b) * τ) (-(3 * b)) s := by
      simpa using (hasDerivAt_id s).const_mul (-(3 * b))
    have hd2 : HasDerivAt (fun τ => Real.exp (-(3 * b) * τ))
        (-(3 * b) * Real.exp (-(3 * b) * s)) s :=
      ((Real.hasDerivAt_exp (-(3 * b) * s)).comp s hlin).congr_deriv (by ring)
    exact (hd1.mul hd2).congr_deriv (by ring)
  have hg_const : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun s => (hg_deriv s).differentiableAt)
      (fun s => (hg_deriv s).deriv) t 0
  have hΦ0 : flow.Φ 0 = id := funext flow.h_zero
  have hjac0 : jac (flow.Φ 0) x = 1 := by
    rw [hΦ0]
    unfold jac fderivToMat3
    rw [fderiv_id]
    exact LinearMap.toMatrix_id stdBasis.toBasis
  have hg0 : g 0 = 1 := by
    dsimp [g]
    rw [hjac0, Matrix.det_one, mul_zero, Real.exp_zero, mul_one]
  rw [hg0] at hg_const
  have hm := congrArg (fun r => r * Real.exp ((3 * b) * t)) hg_const
  dsimp [g] at hm
  rw [mul_assoc, ← Real.exp_add] at hm
  have hzero : -(3 * b) * t + 3 * b * t = 0 := by ring
  simpa [hzero] using hm

end JacobiFormula
end
