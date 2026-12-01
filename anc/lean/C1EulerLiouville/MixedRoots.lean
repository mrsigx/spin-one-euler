import C1EulerLiouville.MixedPlane
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

namespace RealJordan3x3
noncomputable section

/-- A negative trace and nonpositive determinant give an eigenbasis with a
strictly negative first rate and a nonnegative second rate. -/
theorem plane_eigenbasis (M : Vec2 →L[ℝ] Vec2)
    (ht : LinearMap.trace ℝ Vec2 M.toLinearMap < 0)
    (hd : LinearMap.det M.toLinearMap ≤ 0) :
    ∃ α β : ℝ, α < 0 ∧ 0 ≤ β ∧ ∃ u : Module.Basis (Fin 2) ℝ Vec2,
      ∀ i : Fin 2, M (u i) = (![α, β] : Fin 2 → ℝ) i • u i := by
  classical
  let t := LinearMap.trace ℝ Vec2 M.toLinearMap
  let d := LinearMap.det M.toLinearMap
  let r := Real.sqrt (t ^ 2 - 4 * d)
  change t < 0 at ht
  change d ≤ 0 at hd
  have hdisc : 0 ≤ t ^ 2 - 4 * d := by nlinarith [sq_nonneg t]
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = t ^ 2 - 4 * d := Real.sq_sqrt hdisc
  have hrt : -t ≤ r := (Real.le_sqrt (by linarith) hdisc).2 (by nlinarith)
  let α := (t - r) / 2
  let β := (t + r) / 2
  have hα : α < 0 := by dsimp [α]; linarith
  have hβ : 0 ≤ β := by dsimp [β]; linarith
  have hab : α ≠ β := ne_of_lt (hα.trans_le hβ)
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have heval (x : ℝ) : M.toLinearMap.charpoly.eval x = x ^ 2 - t * x + d := by
    rw [← M.toLinearMap.charpoly_toMatrix b, Matrix.charpoly_fin_two]
    simp [t, d, LinearMap.trace_eq_matrix_trace ℝ b]
  have heig (x : ℝ) (hx : x ^ 2 - t * x + d = 0) : Module.End.HasEigenvalue M.toLinearMap x :=
    (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).2 ((heval x).trans hx)
  obtain ⟨a, ha⟩ := (heig α (by dsimp [α]; nlinarith)).exists_hasEigenvector
  obtain ⟨c, hc⟩ := (heig β (by dsimp [β]; nlinarith)).exists_hasEigenvector
  let v : Fin 2 → Vec2 := ![a, c]
  let μ : Fin 2 → ℝ := ![α, β]
  have hinj : Function.Injective μ := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hab hij).elim
    · exact (hab hij.symm).elim
    · rfl
  have hv (i : Fin 2) : Module.End.HasEigenvector M.toLinearMap (μ i) (v i) := by
    fin_cases i
    · exact ha
    · exact hc
  have hind := Module.End.eigenvectors_linearIndependent' M.toLinearMap μ hinj v hv
  have hcard : Fintype.card (Fin 2) = Module.finrank ℝ Vec2 := by simp [Vec2]
  refine ⟨α, β, hα, hβ, basisOfLinearIndependentOfCardEqFinrank hind hcard, ?_⟩
  intro i
  rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  exact (hv i).apply_eq_smul

/-- A positive axial rate and a mixed-sign or singular complementary plane
admit an adapted splitting for the backwards exponential. -/
def from_plane_nonpos (L : Vec3 →L[ℝ] Vec3) (M : Vec2 →L[ℝ] Vec2) (k : ℝ)
    (e : Vec3 ≃L[ℝ] Vec1 × Vec2) (hk : 0 < k)
    (ht : LinearMap.trace ℝ Vec2 M.toLinearMap < 0)
    (hd : LinearMap.det M.toLinearMap ≤ 0)
    (he : ∀ v, e (L v) = (k • (e v).1, M (e v).2)) :
    AdaptedSplitting (NormedSpace.exp (-L)) := by
  apply Classical.choice
  obtain ⟨α, β, hα, hβ, u, hu⟩ := plane_eigenbasis M ht hd
  exact ⟨from_plane_eigenbasis L M k e hk he α β hα hβ u hu⟩

end
end RealJordan3x3
