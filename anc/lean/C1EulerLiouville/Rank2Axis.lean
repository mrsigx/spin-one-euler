import C1EulerLiouville.Rank2Chart

open Set Filter
open scoped Topology NNReal

namespace Rank2LimitSet

/-- In a nonsingleton connected set of equilibria containing a rank-two point,
one can project each point near an interior point of the equilibrium segment to
a nearby equilibrium. Its displacement is bounded by the norm of the field. -/
theorem nearby_limit_point_of_rank_two {B : Vec3 → Vec3} {K : Set Vec3} {p : Vec3}
    (hB : ContDiff ℝ 1 B) (hr : (jac B p).rank = 2) (hK : IsPreconnected K)
    (hp : p ∈ K) (hns : K ≠ {p}) (hzero : ∀ z ∈ K, B z = 0) :
    ∃ q ∈ K, ∃ A > (0 : ℝ), ∀ᶠ y in 𝓝 q,
      ∃ z ∈ K, dist z q ≤ 1 ∧ dist y z ≤ A * ‖B y‖ := by
  obtain ⟨X, Q, k, U, hU, hk, hsrc, hXp, hQ⟩ := chart_at_rank_two hB (hzero p hp) hr
  obtain ⟨other, hother, hne⟩ : ∃ y ∈ K, y ≠ p := by
    by_contra! hall
    exact hns (Subset.antisymm hall (singleton_subset_iff.mpr hp))
  have havoid : X ⁻¹' ({other} : Set Vec3)ᶜ ∈ 𝓝 0 :=
    (X.continuousAt hsrc).preimage_mem_nhds (isClosed_singleton.isOpen_compl.mem_nhds (by
      change X 0 ≠ other
      exact hXp ▸ hne.symm))
  obtain ⟨r, hrpos, hbox⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (inter_mem hU (X.open_source.mem_nhds hsrc)) havoid)
  have hboxeq : Icc (-r) r ×ˢ Metric.closedBall (0 : Vec2) r =
      Metric.closedBall (0 : ℝ × Vec2) r := by
    change _ = Metric.closedBall ((0 : ℝ), (0 : Vec2)) r
    simpa [Real.closedBall_eq_Icc] using closedBall_prod_same (0 : ℝ) (0 : Vec2) r
  rw [← hboxeq] at hbox
  let box := Icc (-r) r ×ˢ Metric.closedBall (0 : Vec2) r
  have hsource : box ⊆ X.source := fun z hz => (hbox hz).1.2
  have hboxU : box ⊆ U := fun z hz => (hbox hz).1.1
  have hout : other ∉ X '' box := by
    rintro ⟨z, hz, hzo⟩
    exact (hbox hz).2 hzo
  have haxis (z) (hz : z ∈ box) (hzK : X z ∈ K) : z.2 = 0 := by
    rw [← hQ z (hsource hz), hzero _ hzK, map_zero]
  have hseg := axis_segment_of_connected hK X hrpos hsource (hXp ▸ hp)
    ⟨other, hother, hout⟩ haxis
  obtain ⟨a, b, hab, ha, hb, hline⟩ :
      ∃ a b : ℝ, a < b ∧ -r ≤ a ∧ b ≤ r ∧ ∀ s ∈ Icc a b, X (s, 0) ∈ K := by
    rcases hseg with h | h
    · exact ⟨0, r, hrpos, neg_nonpos.mpr hrpos.le, le_rfl, h⟩
    · exact ⟨-r, 0, neg_lt_zero.mpr hrpos, le_rfl, hrpos.le, h⟩
  let m := (a + b)/2
  have ham : a < m := by dsimp [m]; linarith
  have hmb : m < b := by dsimp [m]; linarith
  have haxisBox {s : ℝ} (hs : s ∈ Icc a b) : (s, (0 : Vec2)) ∈ box :=
    ⟨⟨ha.trans hs.1, hs.2.trans hb⟩, Metric.mem_closedBall_self hrpos.le⟩
  let q := X (m, 0)
  have hqm : (m, (0 : Vec2)) ∈ box := haxisBox ⟨ham.le, hmb.le⟩
  have hcont : ContinuousAt (fun s : ℝ => X (s, 0)) m :=
    (X.continuousAt (hsource hqm)).comp (f := fun s : ℝ => (s, (0 : Vec2))) (continuousAt_id.prodMk continuousAt_const)
  have hsmall : (fun s : ℝ => X (s, 0)) ⁻¹' Metric.ball q 1 ∈ 𝓝 m :=
    hcont.preimage_mem_nhds (Metric.ball_mem_nhds q zero_lt_one)
  obtain ⟨I, hI, hoI, hmI⟩ := mem_nhds_iff.mp (inter_mem (Ioo_mem_nhds ham hmb) hsmall)
  let O := I ×ˢ Metric.ball (0 : Vec2) r
  have hO : O ⊆ box := by
    rintro ⟨s, w⟩ ⟨hs, hw⟩
    have hs' := (hI hs).1
    exact ⟨⟨ha.trans hs'.1.le, hs'.2.le.trans hb⟩, Metric.ball_subset_closedBall hw⟩
  have hqO : q ∈ X '' O := ⟨(m, 0), ⟨hmI, Metric.mem_ball_self hrpos⟩, rfl⟩
  have hneigh := (X.isOpen_image_of_subset_source (hoI.prod Metric.isOpen_ball)
    (hO.trans hsource)).mem_nhds hqO
  refine ⟨q, hline m ⟨ham.le, hmb.le⟩, (k : ℝ) * ‖Q‖ + 1, by positivity, ?_⟩
  filter_upwards [hneigh] with y hy
  obtain ⟨⟨s, w⟩, hsw, rfl⟩ := hy
  have hsi := hI hsw.1
  have hs : s ∈ Icc a b := ⟨hsi.1.1.le, hsi.1.2.le⟩
  refine ⟨X (s, 0), hline s hs, (Metric.mem_ball.mp hsi.2).le, ?_⟩
  have hnorm : ‖w‖ ≤ ‖Q‖ * ‖B (X (s, w))‖ := by
    calc
      ‖w‖ = ‖Q (B (X (s, w)))‖ := congrArg norm (hQ (s, w) (hsource (hO hsw))).symm
      _ ≤ _ := Q.le_opNorm _
  have hdist := hk.dist_le_mul (s, w) (hboxU (hO hsw)) (s, 0) (hboxU (haxisBox hs))
  rw [dist_prod_same_left, dist_zero_right] at hdist
  calc
    _ ≤ (k : ℝ) * ‖w‖ := hdist
    _ ≤ (k : ℝ) * (‖Q‖ * ‖B (X (s, w))‖) := mul_le_mul_of_nonneg_left hnorm k.coe_nonneg
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

end Rank2LimitSet
