import C1EulerLiouville.Rank2Chart

open Set Filter
open scoped Topology NNReal InnerProductSpace

namespace Rank2LimitSet

private theorem continuous_curl {V : Vec3 → Vec3} (hV : ContDiff ℝ 1 V) :
    Continuous (curl3 V) := by
  have h_fd_cont : Continuous (fun y : Vec3 => fderiv ℝ V y) := hV.continuous_fderiv one_ne_zero
  have h_mat_cont : Continuous (fun y : Vec3 => jac V y) := by
    unfold jac fderivToMat3
    refine continuous_matrix fun i j => ?_
    have hev : Continuous (fun L : Vec3 →L[ℝ] Vec3 => (L (basisVec j)).ofLp i) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp
        ((EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap.comp
          (ContinuousLinearMap.apply ℝ Vec3 (basisVec j)))).continuous
    have h_eq : (fun y : Vec3 => (LinearMap.toMatrix stdBasis.toBasis stdBasis.toBasis
        (fderiv ℝ V y).toLinearMap) i j) = (fun y : Vec3 => ((fderiv ℝ V y) (basisVec j)).ofLp i) := by
      ext y
      have hm := toFun3_apply_clm (fderiv ℝ V y) (basisVec j)
      have hi := congrFun hm i
      have hb : toFun3 (basisVec j) = Pi.single j 1 := by
        ext r; simp [basisVec, stdBasis, toFun3, Pi.single_apply, eq_comm]
      rw [hb, Matrix.mulVec_single_one] at hi
      exact hi.symm
    rw [h_eq]
    exact hev.comp h_fd_cont
  unfold curl3 axialVec ofFun3
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp ?_
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp <;>
    exact ((continuous_apply _).comp ((continuous_apply _).comp h_mat_cont)).sub
      ((continuous_apply _).comp ((continuous_apply _).comp h_mat_cont))

/-- On a fixed ball, the head increment from any equilibrium in the ball is
quadratic in the Euclidean distance from that equilibrium. -/
theorem head_quadratic_from_equilibrium {a b : ℝ} {V : Vec3 → Vec3} {P : Vec3 → ℝ}
    (hsol : ProfileSolution a b V P) (q : Vec3) :
    ∃ M > (0 : ℝ), ∀ y z : Vec3, dist y q ≤ 1 → dist z q ≤ 1 → drift b V z = 0 →
      driftHead a b V P z - driftHead a b V P y ≤ M * (dist y z) ^ 2 := by
  let B := drift b V
  let H := driftHead a b V P
  let S := Metric.closedBall q 3
  have hcomp : IsCompact S := isCompact_closedBall q 3
  obtain ⟨k, hk⟩ := (contDiff_drift b hsol.1).contDiffOn.exists_lipschitzOnWith
    one_ne_zero (convex_closedBall q 3) hcomp
  obtain ⟨W, hW⟩ := (hcomp.image (continuous_curl hsol.1).norm).bddAbove
  let F := |W| + |a - b| + 1
  have hF : 0 < F := by dsimp [F]; positivity
  refine ⟨F * (k + 1), by positivity, ?_⟩
  intro y z hy hz hzero
  let d := dist y z
  have hdz : d ≤ 2 := by
    have ht := dist_triangle y q z
    rw [dist_comm q z] at ht
    dsimp [d]; linarith
  have hzS : z ∈ S := le_trans hz (by norm_num : (1 : ℝ) ≤ 3)
  have hsub : Metric.closedBall z d ⊆ S := by
    intro v hv
    change dist v q ≤ 3
    have hh := Metric.mem_closedBall.mp hv
    linarith [dist_triangle v z q]
  have hder : ∀ v ∈ Metric.closedBall z d, ‖fderiv ℝ H v‖ ≤ F * (k * d) := by
    intro v hv
    have hω : ‖curl3 V v‖ ≤ |W| := (hW ⟨v, hsub hv, rfl⟩).trans (le_abs_self W)
    have hBv : ‖B v‖ ≤ k * d := by
      have hh := hk.dist_le_mul _ (hsub hv) _ hzS
      rw [hzero, dist_zero_right] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hv) k.coe_nonneg)
    have hcross : ‖cross3 (B v) (curl3 V v)‖ ≤ ‖B v‖ * ‖curl3 V v‖ := by
      rw [show ‖cross3 (B v) (curl3 V v)‖ = _ from
        InnerProductGeometry.norm_ofLp_crossProduct (B v) (curl3 V v)]
      exact mul_le_of_le_one_right (by positivity) (Real.sin_le_one _)
    have hg := (drift_head_gradient_identity (hsol.1.differentiable one_ne_zero v)
      (hsol.2.1.differentiable one_ne_zero v) (hsol.2.2.2 v)).1
    have hn : ‖fderiv ℝ H v‖ = ‖grad3 H v‖ :=
      ((InnerProductSpace.toDual ℝ Vec3).symm.norm_map _).symm
    rw [hn, show grad3 H v = cross3 (B v) (curl3 V v) - (a-b) • B v from hg]
    calc
      _ ≤ ‖cross3 (B v) (curl3 V v)‖ + ‖(a-b) • B v‖ := norm_sub_le _ _
      _ ≤ ‖B v‖ * |W| + |a-b| * ‖B v‖ := by
        rw [norm_smul, Real.norm_eq_abs]; gcongr; exact hcross.trans (by gcongr)
      _ ≤ F * ‖B v‖ := by dsimp [F]; nlinarith [norm_nonneg (B v)]
      _ ≤ F * (k * d) := mul_le_mul_of_nonneg_left hBv hF.le
  have hmv := (convex_closedBall z d).norm_image_sub_le_of_norm_fderiv_le
    (fun v _ => differentiable_driftHead a b hsol.1 hsol.2.1 v) hder
    (Metric.mem_closedBall_self (dist_nonneg (x := y) (y := z)))
    (show y ∈ Metric.closedBall z d from Metric.mem_closedBall.mpr le_rfl)
  rw [← dist_eq_norm, Real.dist_eq, abs_sub_comm, ← dist_eq_norm] at hmv
  have h := (le_abs_self (H z - H y)).trans hmv
  change H z - H y ≤ F * (k + 1) * d ^ 2
  calc
    _ ≤ F * (k * d) * d := h
    _ ≤ F * (k + 1) * d ^ 2 := by nlinarith [mul_nonneg hF.le (sq_nonneg d)]

end Rank2LimitSet
