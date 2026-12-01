import C1EulerLiouville.Rank2Axis
import C1EulerLiouville.Rank2Head

open Set Filter
open scoped Topology

theorem rank2_singleton_discharge {a b : ℝ} (hb : 0 < b) (hab : b < a)
    {V : Vec3 → Vec3} {P : Vec3 → ℝ} (hsol : ProfileSolution a b V P) (hsub : Sublinear V)
    (flow : CompleteC1Flow (drift b V)) (hcw : C1CauchyWeber a b V P flow) :
    Rank2SingletonHypothesis b V flow := by
  apply Rank2LimitSet.rank2_singleton_of_quadratic_tubes hb hab hsol hsub flow
  intro x p hbad hp hdet hns L hL
  let K := backwardOmegaLimitSet flow x
  let B := drift b V
  obtain ⟨_, _, hconf⟩ := backward_confinement_and_omega_limit hb hsol.1 hsub flow
  have hconn : IsPreconnected K := (hconf x).2.2.2.1.isPreconnected
  obtain ⟨_, _, _, _, _, hK⟩ := drift_head_monotone_and_limit_eq hb hab hsol hsub flow x
  have hz : ∀ z ∈ K, B z = 0 := fun z h => (hK z h).1
  have hr := (bad_eq_rank2_and_simple_zero hb hab hsol flow hcw hbad hdet).1
  obtain ⟨q, hq, A, hA, hnear⟩ := Rank2LimitSet.nearby_limit_point_of_rank_two
    (contDiff_drift b hsol.1) hr hconn hp hns hz
  obtain ⟨M, hM, hquad⟩ := Rank2LimitSet.head_quadratic_from_equilibrium hsol q
  obtain ⟨r, hrpos, hrsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem hnear (Metric.closedBall_mem_nhds q one_pos))
  refine ⟨q, hq, M * A ^ 2, by positivity, r, hrpos, ?_⟩
  intro y hy
  obtain ⟨⟨z, hzk, hzq, hyz⟩, hyq⟩ := hrsub (Metric.mem_closedBall.mpr hy)
  rw [← hL z hzk]
  calc
    _ ≤ M * dist y z ^ 2 := hquad y z (Metric.mem_closedBall.mp hyq) hzq (hz z hzk)
    _ ≤ M * (A * ‖B y‖) ^ 2 := by gcongr
    _ = M * A ^ 2 * ‖B y‖ ^ 2 := by ring
