import C1EulerLiouville.Rank2LimitSet
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Geometry.Euclidean.Angle.Unoriented.CrossProduct

open Set Filter
open scoped Topology NNReal InnerProductSpace

namespace Rank2LimitSet

/-- A rank-two derivative provides two independent transverse components of
the field. Their vanishing is necessary for equilibrium. -/
theorem chart_at_rank_two {B : Vec3 → Vec3} {p : Vec3} (hB : ContDiff ℝ 1 B)
    (hp : B p = 0) (hr : (jac B p).rank = 2) :
    ∃ (X : OpenPartialHomeomorph (ℝ × Vec2) Vec3) (Q : Vec3 →L[ℝ] Vec2)
      (k : ℝ≥0) (U : Set (ℝ × Vec2)), U ∈ 𝓝 0 ∧ LipschitzOnWith k X U ∧
      0 ∈ X.source ∧ X 0 = p ∧ ∀ z ∈ X.source, Q (B (X z)) = z.2 := by
  let A := fderiv ℝ B p
  let R := LinearMap.range A.toLinearMap
  let K := LinearMap.ker A.toLinearMap
  have hR : Module.finrank ℝ R = 2 := by
    rw [Matrix.rank_eq_finrank_range_toLin (jac B p) stdBasis.toBasis stdBasis.toBasis] at hr
    have he : Matrix.toLin stdBasis.toBasis stdBasis.toBasis (jac B p) = A.toLinearMap :=
      (LinearMap.toMatrix stdBasis.toBasis stdBasis.toBasis).symm_apply_apply A.toLinearMap
    rw [he] at hr
    exact hr
  have hK : Module.finrank ℝ K = 1 := by
    have h := A.toLinearMap.finrank_range_add_finrank_ker
    change Module.finrank ℝ R + Module.finrank ℝ K = Module.finrank ℝ Vec3 at h
    rw [hR] at h
    simp at h
    omega
  let ek : K ≃L[ℝ] ℝ := (LinearEquiv.ofFinrankEq K ℝ (by simpa using hK)).toContinuousLinearEquiv
  let er : R ≃L[ℝ] Vec2 := (LinearEquiv.ofFinrankEq R Vec2 (by simpa using hR)).toContinuousLinearEquiv
  let l := ek.toContinuousLinearMap.comp K.orthogonalProjectionOnto
  let Q := er.toContinuousLinearMap.comp R.orthogonalProjectionOnto
  let J := l.prod (Q.comp A)
  have hinj : Function.Injective J := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    change (l v, Q (A v)) = 0 at hv
    have hRv : A v ∈ R := ⟨v, rfl⟩
    have he : Q (A v) = er ⟨A v, hRv⟩ :=
      congrArg er (R.orthogonalProjectionOnto_mem_subspace_eq_self ⟨A v, hRv⟩)
    have hev : er ⟨A v, hRv⟩ = 0 := he ▸ congrArg Prod.snd hv
    have hAv := congrArg Subtype.val ((er.map_eq_zero_iff).mp hev)
    have hKv : v ∈ K := hAv
    have hl : l v = ek ⟨v, hKv⟩ :=
      congrArg ek (K.orthogonalProjectionOnto_mem_subspace_eq_self ⟨v, hKv⟩)
    have hek : ek ⟨v, hKv⟩ = 0 := hl ▸ congrArg Prod.fst hv
    exact congrArg Subtype.val ((ek.map_eq_zero_iff).mp hek)
  have hsur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := J.toLinearMap) (by simp)).mp hinj
  let e := (LinearEquiv.ofBijective J.toLinearMap ⟨hinj, hsur⟩).toContinuousLinearEquiv
  let f := fun y => (l y - l p, Q (B y))
  have hfd : HasFDerivAt f (e : Vec3 →L[ℝ] ℝ × Vec2) p :=
    (l.hasFDerivAt.sub_const (l p)).prodMk
      (Q.hasFDerivAt.comp p (hB.differentiable one_ne_zero p).hasFDerivAt)
  have hfc : ContDiffAt ℝ 1 f p :=
    (l.contDiff.sub contDiff_const).contDiffAt.prodMk (Q.contDiff.comp hB).contDiffAt
  let T := hfc.toOpenPartialHomeomorph f hfd one_ne_zero
  have hfp : f p = 0 := by simp [f, hp]
  have hpt : p ∈ T.source := hfc.mem_toOpenPartialHomeomorph_source hfd one_ne_zero
  have hz : T p = 0 := hfp
  have hx0 : T.symm 0 = p := hz ▸ T.left_inv hpt
  have hdiff : ContDiffAt ℝ 1 T.symm (f p) := hfc.to_localInverse hfd one_ne_zero
  rw [hfp] at hdiff
  obtain ⟨k, U, hU, hk⟩ := hdiff.exists_lipschitzOnWith
  refine ⟨T.symm, Q, k, U, hU, hk, hz ▸ T.map_source hpt, hx0, ?_⟩
  intro z hz'
  exact congrArg Prod.snd (T.right_inv hz')

end Rank2LimitSet
