import C1EulerLiouville.DriftHead
import C1EulerLiouville.InvariantPlane
import C1EulerLiouville.AdaptedPlane
import C1EulerLiouville.StablePlane
import C1EulerLiouville.MixedRoots

/-- Every bad equilibrium admits expanding and complementary coordinates for
the derivative of the time-minus-one map. -/
noncomputable def adapted_splitting_discharge {a b : ℝ} (hb : 0 < b) (hab : b < a)
    {V : Vec3 → Vec3} {P : Vec3 → ℝ} (hsol : ProfileSolution a b V P)
    (flow : CompleteC1Flow (drift b V)) (hcw : C1CauchyWeber a b V P flow)
    {p : Vec3} (hp : IsBadEquilibrium b V p) :
    AdaptedSplitting (fderiv ℝ (flow.Φ (-1)) p) := by
  apply Classical.choice
  rw [fderiv_flow_neg_one_at_eq_exp (contDiff_drift b hsol.1) flow hp.1]
  obtain ⟨k, e, M, hk, ht, he⟩ := RealJordan3x3.bad_generator_blocks hb hab hsol flow hcw hp
  by_cases hd : 0 < LinearMap.det M.toLinearMap
  · obtain ⟨j, μ, hμ, hj⟩ := RealJordan3x3.planar_stable_exp M ht hd
    exact ⟨RealJordan3x3.from_planar_expansion _ M k e hk he j μ hμ hj⟩
  · exact ⟨RealJordan3x3.from_plane_nonpos _ M k e hk ht (le_of_not_gt hd) he⟩
