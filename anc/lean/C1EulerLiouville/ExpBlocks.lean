import C1EulerLiouville.RealJordan3x3
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap

open scoped InnerProductSpace
namespace RealJordan3x3

/-- Intertwining descends to the exponential, including rectangular coordinate
projections. This follows term by term from the absolutely convergent series. -/
theorem exp_apply_intertwine {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (T : E →L[ℝ] F) (L : E →L[ℝ] E) (M : F →L[ℝ] F)
    (h : ∀ v, T (L v) = M (T v)) (v : E) :
    T (NormedSpace.exp L v) = NormedSpace.exp M (T v) := by
  have hp (n : ℕ) (u : E) : T ((L ^ n) u) = (M ^ n) (T u) := by
    induction n generalizing u with
    | zero => simp
    | succ n ih => simpa [pow_succ, mul_apply_eq_comp, h] using ih (L u)
  have hx := T.hasSum ((ContinuousLinearMap.apply ℝ E v).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) L))
  have hy := (ContinuousLinearMap.apply ℝ F (T v)).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) M)
  apply hx.unique
  convert hy using 1
  funext n
  change T ((n.factorial : ℝ)⁻¹ • ((L ^ n) v)) = (n.factorial : ℝ)⁻¹ • ((M ^ n) (T v))
  rw [map_smul, hp]
  rfl

/-- Exponentiation of a real scalar block in continuous linear coordinates. -/
theorem exp_smul_id_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (k : ℝ) (v : E) :
    NormedSpace.exp (k • ContinuousLinearMap.id ℝ E) v = Real.exp k • v := by
  have h := NormedSpace.algebraMap_exp_comm (𝕂 := ℝ) (𝔸 := E →L[ℝ] E) k
  rw [← Real.exp_eq_exp_ℝ, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one] at h
  exact congrArg (fun A : E →L[ℝ] E => A v) h.symm

end RealJordan3x3
