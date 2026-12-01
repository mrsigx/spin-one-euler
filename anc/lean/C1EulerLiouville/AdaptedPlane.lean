import C1EulerLiouville.ExpBlocks

noncomputable section
namespace RealJordan3x3

/-- The negative time-one map in eigenline and invariant-plane coordinates. -/
theorem exp_generator_blocks (L : Vec3 →L[ℝ] Vec3) (M : Vec2 →L[ℝ] Vec2) (k : ℝ)
    (e : Vec3 ≃L[ℝ] Vec1 × Vec2) (he : ∀ v, e (L v) = (k • (e v).1, M (e v).2)) (v : Vec3) :
    e (NormedSpace.exp (-L) v) =
      (Real.exp (-k) • (e v).1, NormedSpace.exp (-M) (e v).2) := by
  let p := (ContinuousLinearMap.fst ℝ Vec1 Vec2).comp e.toContinuousLinearMap
  let q := (ContinuousLinearMap.snd ℝ Vec1 Vec2).comp e.toContinuousLinearMap
  have hp (x : Vec3) : p ((-L) x) = ((-k) • ContinuousLinearMap.id ℝ Vec1) (p x) := by
    change (e (-(L x))).1 = (-k) • (e x).1
    rw [map_neg, he, neg_smul]
    rfl
  have hq (x : Vec3) : q ((-L) x) = (-M) (q x) := by
    change (e (-(L x))).2 = -(M (e x).2)
    rw [map_neg, he]
    rfl
  apply Prod.ext
  · exact (exp_apply_intertwine p _ _ hp v).trans (exp_smul_id_apply (-k) _)
  · exact exp_apply_intertwine q _ _ hq v

/-- If the inverse time-one map expands the plane, this plane is the
two-dimensional expanding factor; the complementary line contracts. -/
def from_planar_expansion (L : Vec3 →L[ℝ] Vec3) (M : Vec2 →L[ℝ] Vec2)
    (k : ℝ) (e : Vec3 ≃L[ℝ] Vec1 × Vec2) (hk : 0 < k)
    (he : ∀ v, e (L v) = (k • (e v).1, M (e v).2))
    (j : Vec2 ≃L[ℝ] Vec2) (μ : ℝ) (hμ : 1 < μ)
    (hj : ∀ v, μ * ‖j v‖ ≤ ‖j (NormedSpace.exp (-M) v)‖) :
    AdaptedSplitting (NormedSpace.exp (-L)) := by
  let h := (e.trans (ContinuousLinearEquiv.prodComm ℝ Vec1 Vec2)).trans
    (j.prodCongr (ContinuousLinearEquiv.refl ℝ Vec1))
  let DE := j.toContinuousLinearMap.comp ((NormedSpace.exp (-M)).comp j.symm.toContinuousLinearMap)
  let DF := Real.exp (-k) • ContinuousLinearMap.id ℝ Vec1
  refine .twoOne ⟨h, DE, DF, ?_, (1+μ)/2, μ, ⟨by linarith, by linarith⟩, ?_, ?_⟩
  · intro v
    change (j (e (NormedSpace.exp (-L) v)).2, (e (NormedSpace.exp (-L) v)).1) =
      (j (NormedSpace.exp (-M) (j.symm (j (e v).2))), Real.exp (-k) • (e v).1)
    rw [exp_generator_blocks L M k e he, j.symm_apply_apply]
  · intro v
    have hb := hj (j.symm v)
    rwa [j.apply_symm_apply] at hb
  · intro v
    change ‖Real.exp (-k) • v‖ ≤ _ * ‖v‖
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hk)])
      (norm_nonneg _)

end RealJordan3x3
