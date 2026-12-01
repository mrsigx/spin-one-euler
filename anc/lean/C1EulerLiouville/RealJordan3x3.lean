import C1EulerLiouville.Spectrum

namespace RealJordan3x3
noncomputable section

/-- The exponential of the negative real Jordan block in scaled coordinates
acts by a scalar times this shear. -/
def shear (δ : ℝ) (v : Vec2) : Vec2 := v - δ • PiLp.single 2 0 (v 1)

theorem norm_shear_bounds {δ : ℝ} (hδ : 0 ≤ δ) (v : Vec2) :
    (1 - δ) * ‖v‖ ≤ ‖shear δ v‖ ∧ ‖shear δ v‖ ≤ (1 + δ) * ‖v‖ := by
  have hc : |v 1| ≤ ‖v‖ := by
    have h := EuclideanSpace.real_norm_sq_eq v
    rw [Fin.sum_univ_two] at h
    exact abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (v 0)]) (norm_nonneg _)
  let w : Vec2 := δ • PiLp.single 2 0 (v 1)
  have hw : ‖w‖ ≤ δ * ‖v‖ := by
    dsimp [w]
    rw [norm_smul, Real.norm_of_nonneg hδ, PiLp.norm_single]
    exact mul_le_mul_of_nonneg_left hc hδ
  change (1 - δ) * ‖v‖ ≤ ‖v - w‖ ∧ ‖v - w‖ ≤ (1 + δ) * ‖v‖
  constructor
  · linarith [norm_sub_norm_le v w]
  · linarith [norm_sub_le v w]

/-- A contracting or neutral real Jordan block can be scaled so that its
operator norm is strictly below a prescribed expanding multiplier. -/
theorem complementary_jordan_rate {r μ : ℝ} (hr : 0 ≤ r) (hμ : 1 < μ) :
    ∃ δ lam' : ℝ, 0 < δ ∧ 1 < lam' ∧ lam' < μ ∧
      ∀ v : Vec2, ‖Real.exp (-r) • shear δ v‖ ≤ lam' * ‖v‖ := by
  let δ := (μ - 1) / 4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  refine ⟨δ, 1 + δ, hδ, by linarith, by dsimp [δ]; linarith, ?_⟩
  intro v
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr))).trans
    (norm_shear_bounds hδ.le v).2

/-- With a negative repeated root, scaling the nilpotent part leaves a
uniform expansion factor strictly above one in the ordinary Euclidean norm. -/
theorem expanding_jordan_rate {r : ℝ} (hr : r < 0) :
    ∃ δ lam' μ : ℝ, 0 < δ ∧ 1 < lam' ∧ lam' < μ ∧
      ∀ v : Vec2, μ * ‖v‖ ≤ ‖Real.exp (-r) • shear δ v‖ := by
  let δ := (1 - Real.exp r) / 2
  let μ := Real.exp (-r) * (1 - δ)
  have her : Real.exp r < 1 := Real.exp_lt_one_iff.mpr hr
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hμ : 1 < μ := by
    have hprod : Real.exp (-r) * Real.exp r = 1 := by rw [← Real.exp_add]; simp
    have hgap : Real.exp r < 1 - δ := by dsimp [δ]; linarith
    exact hprod ▸ (mul_lt_mul_of_pos_left hgap (Real.exp_pos (-r)))
  refine ⟨δ, (1 + μ) / 2, μ, hδ, by linarith, by linarith, ?_⟩
  intro v
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  dsimp [μ]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_shear_bounds hδ.le v).1 (Real.exp_pos _).le

end
end RealJordan3x3
