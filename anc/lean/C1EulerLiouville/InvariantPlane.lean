import C1EulerLiouville.Spectrum
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Trace

open scoped InnerProductSpace Matrix
noncomputable section
namespace RealJordan3x3

private theorem transpose_mul_axial (A : Mat3) :
    Aᵀ *ᵥ toFun3 (axialVec A) = A *ᵥ toFun3 (axialVec A) := by
  ext i
  fin_cases i <;> simp [axialVec, toFun3, ofFun3, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three, Matrix.transpose_apply] <;> ring

private theorem shared_eigenvector {a b : ℝ} (hab : b < a)
    {V : Vec3 → Vec3} {P : Vec3 → ℝ} (hsol : ProfileSolution a b V P)
    (flow : CompleteC1Flow (drift b V)) (hcw : C1CauchyWeber a b V P flow)
    {p : Vec3} (hp : IsBadEquilibrium b V p) :
    ∃ (k : ℝ) (w : Vec3), 3 * b < k ∧ w ≠ 0 ∧
      (fderiv ℝ (drift b V) p) w = k • w ∧
      (fderiv ℝ (drift b V) p).adjoint w = k • w := by
  let L := fderiv ℝ (drift b V) p
  let A := fderivToMat3 L
  have ofM {J : Vec3 →L[ℝ] Vec3} {v : Vec3} {k : ℝ}
      (h : fderivToMat3 J *ᵥ toFun3 v = k • toFun3 v) : J v = k • v := by
    apply (EuclideanSpace.equiv (Fin 3) ℝ).injective
    change toFun3 (J v) = k • toFun3 v
    rw [toFun3_apply_clm, h]
  by_cases hzero : axialVec A = 0
  · have hsym := (axialVec_eq_zero_iff_symmetric A).mp hzero
    have hS : symPart A = A := by
      unfold symPart
      rw [← hsym, ← two_smul ℝ A, smul_smul]
      norm_num
    obtain ⟨i, hi⟩ := (isBadEquilibrium_iff_max_eig.mp hp).2
    let H := isHermitian_symPart A
    let w := H.eigenvectorBasis i
    let k := H.eigenvalues i
    have he : A *ᵥ toFun3 w = k • toFun3 w := by
      have h := H.mulVec_eigenvectorBasis i
      change symPart A *ᵥ toFun3 w = k • toFun3 w at h
      rwa [hS] at h
    refine ⟨k, w, hi, H.eigenvectorBasis.toBasis.ne_zero i, ofM he, ofM ?_⟩
    rw [fderivToMat3_adjoint]
    exact hsym ▸ he
  · let w := axialVec A
    have hcw' : L w = (a + 2*b) • w := by
      change L (axialVec (jac (drift b V) p)) = (a + 2*b) • axialVec (jac (drift b V) p)
      rw [axialVec_jac_drift]
      exact drift_jac_curl_at_eq hsol.1 flow hcw hp.1
    have hw : A *ᵥ toFun3 w = (a + 2*b) • toFun3 w := by
      rw [show A *ᵥ toFun3 w = toFun3 (L w) from (toFun3_apply_clm L w).symm, hcw']
      rfl
    refine ⟨a + 2*b, w, by linarith, hzero, hcw', ofM ?_⟩
    rw [fderivToMat3_adjoint]
    exact (transpose_mul_axial A).trans hw


/-- Coordinates on a common eigenline and its orthogonal invariant plane.
The trace of the plane restriction is exactly the trace left by the line. -/
theorem isolate_shared_eigenline (L : Vec3 →L[ℝ] Vec3) {w : Vec3} {k : ℝ}
    (hw : w ≠ 0) (hv : L w = k • w) (hv' : L.adjoint w = k • w) :
    ∃ (e : Vec3 ≃L[ℝ] Vec1 × Vec2) (M : Vec2 →L[ℝ] Vec2),
      (∀ v, e (L v) = (k • (e v).1, M (e v).2)) ∧
      LinearMap.trace ℝ Vec2 M.toLinearMap = LinearMap.trace ℝ Vec3 L.toLinearMap - k := by
  let E := Submodule.span ℝ {w}
  let F := Eᗮ
  have dimE : Module.finrank ℝ E = 1 := finrank_span_singleton hw
  have dimF : Module.finrank ℝ F = 2 := by
    have h := E.finrank_add_finrank_orthogonal
    change Module.finrank ℝ E + Module.finrank ℝ F = Module.finrank ℝ Vec3 at h
    rw [dimE] at h
    simp at h
    omega
  let ee : E ≃ₗ[ℝ] Vec1 := LinearEquiv.ofFinrankEq E Vec1 (by simpa using dimE)
  let ef : F ≃ₗ[ℝ] Vec2 := LinearEquiv.ofFinrankEq F Vec2 (by simpa using dimF)
  have invF : ∀ x ∈ F, L x ∈ F := by
    intro x hx
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    rw [← L.adjoint_inner_left, hv', real_inner_smul_left,
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp hx, mul_zero]
  have actE : ∀ v : E, L v = k • (v : Vec3) := by
    intro v
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp v.property
    rw [← hs, map_smul, hv, smul_comm s k]
  let d := E.prodEquivOfIsCompl F E.isCompl_orthogonal
  let P := (ee.symm.prodCongr ef.symm).trans d
  let e := P.symm.toContinuousLinearEquiv
  let N : F →ₗ[ℝ] F := L.toLinearMap.restrict invF
  let M : Vec2 →L[ℝ] Vec2 := LinearMap.toContinuousLinearMap (ef.conj N)
  have hback (t : Vec1 × Vec2) : L (P t) = P (k • t.1, M t.2) := by
    change L ((ee.symm t.1 : Vec3) + (ef.symm t.2 : Vec3)) =
      (ee.symm (k • t.1) : Vec3) + (ef.symm (M t.2) : Vec3)
    rw [map_add, actE, map_smul]
    congr 1
    change ((N (ef.symm t.2) : F) : Vec3) = (ef.symm (ef (N (ef.symm t.2))) : Vec3)
    rw [ef.symm_apply_apply]
  have he (v : Vec3) : e (L v) = (k • (e v).1, M (e v).2) := by
    apply P.injective
    change P (P.symm (L v)) = _
    rw [P.apply_symm_apply, ← hback]
    change L v = L (P (P.symm v))
    rw [P.apply_symm_apply]
  refine ⟨e, M, he, ?_⟩
  have hmap : e.toLinearEquiv.conj L.toLinearMap =
      (k • (LinearMap.id : Vec1 →ₗ[ℝ] Vec1)).prodMap M.toLinearMap := by
    apply LinearMap.ext
    intro t
    change e (L (e.symm t)) = (k • t.1, M t.2)
    rw [he, e.apply_symm_apply]
  have htr := LinearMap.trace_conj' L.toLinearMap e.toLinearEquiv
  rw [hmap, LinearMap.trace_prodMap', map_smul, LinearMap.trace_id] at htr
  simp at htr
  linarith

/-- A bad equilibrium leaves a plane of strictly negative trace after splitting off
the common expanding eigenline of its spatial derivative and adjoint. -/
theorem bad_generator_blocks {a b : ℝ} (hb : 0 < b) (hab : b < a)
    {V : Vec3 → Vec3} {P : Vec3 → ℝ} (hsol : ProfileSolution a b V P)
    (flow : CompleteC1Flow (drift b V)) (hcw : C1CauchyWeber a b V P flow)
    {p : Vec3} (hp : IsBadEquilibrium b V p) :
    ∃ (k : ℝ) (e : Vec3 ≃L[ℝ] Vec1 × Vec2) (M : Vec2 →L[ℝ] Vec2),
      0 < k ∧ LinearMap.trace ℝ Vec2 M.toLinearMap < 0 ∧
      ∀ v, e (fderiv ℝ (drift b V) p v) = (k • (e v).1, M (e v).2) := by
  obtain ⟨k, w, hk, hw, hv, hv'⟩ := shared_eigenvector hab hsol flow hcw hp
  obtain ⟨e, M, he, ht⟩ := isolate_shared_eigenline _ hw hv hv'
  have hf : fderiv ℝ (drift b V) p = b • ContinuousLinearMap.id ℝ Vec3 + fderiv ℝ V p :=
    (((hasFDerivAt_id p).const_smul b).add (hsol.1.differentiable one_ne_zero p).hasFDerivAt).fderiv
  have hd : LinearMap.trace ℝ Vec3 (fderiv ℝ V p).toLinearMap = 0 := by
    rw [LinearMap.trace_eq_matrix_trace ℝ stdBasis.toBasis]
    exact hsol.2.2.1 p
  rw [hf, ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
    map_add, map_smul, hd] at ht
  change LinearMap.trace ℝ Vec2 M.toLinearMap =
    b • LinearMap.trace ℝ Vec3 LinearMap.id + 0 - k at ht
  rw [LinearMap.trace_id] at ht
  simp at ht
  exact ⟨k, e, M, by linarith, by linarith, he⟩

end RealJordan3x3
