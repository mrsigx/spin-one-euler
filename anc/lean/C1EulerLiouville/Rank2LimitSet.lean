import C1EulerLiouville.DriftHead
import C1EulerLiouville.Spectrum
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

open Set Filter
open scoped Topology InnerProductSpace

namespace Rank2LimitSet

/-- The determinant-nonzero branch of the singleton assertion. -/
theorem singleton_of_det_ne_zero {a b : ℝ} (hb : 0 < b) (hab : b < a)
    {V : Vec3 → Vec3} {P : Vec3 → ℝ} (hsol : ProfileSolution a b V P) (hsub : Sublinear V)
    (flow : CompleteC1Flow (drift b V)) {x p : Vec3}
    (hp : p ∈ backwardOmegaLimitSet flow x) (hdet : (jac (drift b V) p).det ≠ 0) :
    backwardOmegaLimitSet flow x = {p} := by
  let B := drift b V
  let K := backwardOmegaLimitSet flow x
  have hB : ContDiff ℝ 1 B := contDiff_drift b hsol.1
  obtain ⟨_, _, hconf⟩ := backward_confinement_and_omega_limit hb hsol.1 hsub flow
  have hconn : IsPreconnected K := (hconf x).2.2.2.1.isPreconnected
  obtain ⟨_, _, _, _, _, hzeros⟩ := drift_head_monotone_and_limit_eq hb hab hsol hsub flow x
  let A : Vec3 ≃ₗ[ℝ] Vec3 := LinearEquiv.ofIsUnitDet (v := stdBasis.toBasis)
    (v' := stdBasis.toBasis) (f := (fderiv ℝ B p).toLinearMap) (isUnit_iff_ne_zero.mpr hdet)
  have hA : HasFDerivAt B (A.toContinuousLinearEquiv : Vec3 →L[ℝ] Vec3) p := by
    have heq : (A.toContinuousLinearEquiv : Vec3 →L[ℝ] Vec3) = fderiv ℝ B p :=
      ContinuousLinearMap.ext fun _ => rfl
    rw [heq]
    exact (hB.differentiable one_ne_zero p).hasFDerivAt
  have hs := hB.contDiffAt.hasStrictFDerivAt' hA one_ne_zero
  have hinv := hs.eventually_left_inverse
  obtain ⟨U, hU, hUopen, hpU⟩ := mem_nhds_iff.mp hinv
  have hisol {y : Vec3} (hy : y ∈ K) (hyU : y ∈ U) : y = p := by
    have hz : B y = B p := (hzeros y hy).1.trans (hzeros p hp).1.symm
    let g := hs.localInverse B A.toContinuousLinearEquiv p
    have hyinv : g (B y) = y := hU hyU
    have hpinv : g (B p) = p := hU hpU
    exact hyinv.symm.trans ((congrArg g hz).trans hpinv)
  have hcover : K ⊆ U ∪ ({p} : Set Vec3)ᶜ := by
    intro y _
    by_cases hy : y = p
    · exact Or.inl (hy ▸ hpU)
    · exact Or.inr hy
  apply Set.Subset.antisymm _ (singleton_subset_iff.mpr hp)
  intro y hy
  by_contra hyout
  obtain ⟨q, hqK, hqU, hqout⟩ :=
    hconn U ({p} : Set Vec3)ᶜ hUopen isClosed_singleton.isOpen_compl hcover
      ⟨p, hp, hpU⟩ ⟨y, hy, hyout⟩
  exact hqout (hisol hqK hqU)

/-- If both axis endpoints miss K, a closed box whose K-points are all in its
open interior cannot separate two points of the connected limit set. -/
theorem no_separating_box {X : Type*} [TopologicalSpace X] {K U C : Set X}
    (hK : IsPreconnected K) (hU : IsOpen U) (hC : IsClosed C) (hUC : U ⊆ C)
    (hinside : K ∩ C ⊆ U) (hvisit : (K ∩ U).Nonempty) : K ⊆ C := by
  have hcover : K ⊆ U ∪ Cᶜ := by
    intro x hx
    by_cases hxC : x ∈ C
    · exact Or.inl (hinside ⟨hx, hxC⟩)
    · exact Or.inr hxC
  exact (hK.subset_left_of_subset_union hU hC.isOpen_compl
    (Set.disjoint_left.mpr fun _ hxU hxC => hxC (hUC hxU)) hcover hvisit).trans hUC


/-- A connected set confined to the coordinate axis inside a box that misses
some of the set must contain one entire half-axis segment. Only points already
known to lie in K are required to have transverse coordinate zero. -/
theorem axis_segment_of_connected {K : Set Vec3} (hK : IsPreconnected K)
    (chart : OpenPartialHomeomorph (ℝ × Vec2) Vec3) {r : ℝ} (hr : 0 < r)
    (hdom : Icc (-r) r ×ˢ Metric.closedBall (0 : Vec2) r ⊆ chart.source)
    (hcenter : chart (0, 0) ∈ K)
    (hout : ∃ q ∈ K, q ∉ chart '' (Icc (-r) r ×ˢ Metric.closedBall (0 : Vec2) r))
    (haxis : ∀ z ∈ Icc (-r) r ×ˢ Metric.closedBall (0 : Vec2) r,
      chart z ∈ K → z.2 = 0) :
    (∀ s ∈ Icc 0 r, chart (s, 0) ∈ K) ∨ (∀ s ∈ Icc (-r) 0, chart (s, 0) ∈ K) := by
  by_contra! h
  obtain ⟨⟨v, hv, hvK⟩, u, hu, huK⟩ := h
  have hu0 : u < 0 := lt_of_le_of_ne hu.2 (fun heq => huK (heq ▸ hcenter))
  have hv0 : 0 < v := lt_of_le_of_ne hv.1 (fun heq => hvK (heq ▸ hcenter))
  let O := Ioo u v ×ˢ Metric.ball (0 : Vec2) r
  let C := Icc u v ×ˢ Metric.closedBall (0 : Vec2) r
  have hOC : O ⊆ C := Set.prod_mono Ioo_subset_Icc_self Metric.ball_subset_closedBall
  have hCbox : C ⊆ Icc (-r) r ×ˢ Metric.closedBall (0 : Vec2) r :=
    Set.prod_mono (Icc_subset_Icc hu.1 hv.2) Subset.rfl
  have hCd := hCbox.trans hdom
  have hopen := chart.isOpen_image_of_subset_source (isOpen_Ioo.prod Metric.isOpen_ball)
    (hOC.trans hCd)
  have hclosed : IsClosed (chart '' C) :=
    ((isCompact_Icc.prod (isCompact_closedBall (0 : Vec2) r)).image_of_continuousOn
      (chart.continuousOn.mono hCd)).isClosed
  have hvisit : (K ∩ chart '' O).Nonempty :=
    ⟨_, hcenter, (0, 0), ⟨⟨hu0, hv0⟩, Metric.mem_ball_self hr⟩, rfl⟩
  have hinside : K ∩ chart '' C ⊆ chart '' O := by
    rintro _ ⟨hy, ⟨⟨s,w⟩, hz, rfl⟩⟩
    have hw : w = 0 := haxis _ (hCbox hz) hy
    subst w
    refine ⟨(s, 0), ⟨⟨?_, ?_⟩, Metric.mem_ball_self hr⟩, rfl⟩
    · exact lt_of_le_of_ne hz.1.1 (fun heq => huK (heq.symm ▸ hy))
    · exact lt_of_le_of_ne hz.1.2 (fun heq => hvK (heq ▸ hy))
  have hsub := no_separating_box hK hopen hclosed (Set.image_mono hOC) hinside hvisit
  obtain ⟨q, hq, hqout⟩ := hout
  exact hqout (Set.image_mono hCbox (hsub hq))


/-- In a tube where the head deficit is controlled by squared speed, the
remaining square-root deficit bounds every orbit displacement (paper Eq. 13). -/
theorem displacement_le_of_head_gap {z : ℝ → Vec3} {v : ℝ → Vec3} {H : ℝ → ℝ}
    {L d C t₁ t₂ : ℝ} (hd : 0 < d) (hC : 0 < C) (ht : t₁ ≤ t₂)
    (hz : ∀ t ∈ Icc t₁ t₂, HasDerivAt z (v t) t)
    (hH : ∀ t ∈ Icc t₁ t₂, HasDerivAt H (d * ‖v t‖ ^ 2) t)
    (hgap : ∀ t ∈ Icc t₁ t₂, 0 < L - H t)
    (htube : ∀ t ∈ Icc t₁ t₂, L - H t ≤ C * ‖v t‖ ^ 2) :
    ‖z t₂ - z t₁‖ ≤ (2 * Real.sqrt C / d) * Real.sqrt (L - H t₁) := by
  let S := fun t => Real.sqrt (L - H t)
  let c := 2 * Real.sqrt C / d
  have hc : 0 < c := by dsimp [c]; positivity
  have hS {t} (ht' : t ∈ Icc t₁ t₂) :
      HasDerivAt S (-(d * ‖v t‖ ^ 2) / (2 * S t)) t := by
    exact ((hH t ht').const_sub L).sqrt (hgap t ht').ne'
  have hbound {t} (ht' : t ∈ Icc t₁ t₂) : S t ≤ Real.sqrt C * ‖v t‖ := by
    simpa [S, Real.sqrt_mul hC.le, Real.sqrt_sq (norm_nonneg _)] using
      Real.sqrt_le_sqrt (htube t ht')
  let F := fun t => z t - z t₁
  let B := fun t => c * (S t₁ - S t)
  let B' := fun t => c * (0 - (-(d * ‖v t‖ ^ 2) / (2 * S t)))
  have hF {t} (ht' : t ∈ Icc t₁ t₂) : HasDerivAt F (v t) t :=
    (hz t ht').sub_const _
  have hB {t} (ht' : t ∈ Icc t₁ t₂) : HasDerivAt B (B' t) t := by
    simpa [B, B'] using ((hS ht').const_sub (S t₁)).const_mul c
  have hrate {t} (ht' : t ∈ Icc t₁ t₂) : ‖v t‖ ≤ B' t := by
    have hspos : 0 < S t := Real.sqrt_pos.2 (hgap t ht')
    have hmul := mul_le_mul_of_nonneg_right (hbound ht') (norm_nonneg (v t))
    dsimp [B', c]
    field_simp [hd.ne', hspos.ne', hd, hspos]
    nlinarith [mul_le_mul_of_nonneg_left hmul hd.le]
  have hstep : ‖F t₂‖ ≤ B t₂ := image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (fun t ht' => (hF ht').continuousAt.continuousWithinAt)
    (fun t ht' => (hF (Ico_subset_Icc_self ht')).hasDerivWithinAt)
    (by simp [F, B]) (fun t ht' => (hB ht').continuousAt.continuousWithinAt)
    (fun t ht' => (hB (Ico_subset_Icc_self ht')).hasDerivWithinAt)
    (fun t ht' => hrate (Ico_subset_Icc_self ht')) (right_mem_Icc.mpr ht)
  exact hstep.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (Real.sqrt_nonneg _)) hc.le)


/-- A finite visit to the limiting head value makes the subsequent head
constant. The flow law then identifies the entire orbit with one equilibrium. -/
theorem strict_gap_or_singleton {a b : ℝ} (hb : 0 < b) (hab : b < a)
    {V : Vec3 → Vec3} {P : Vec3 → ℝ} (hsol : ProfileSolution a b V P) (hsub : Sublinear V)
    (flow : CompleteC1Flow (drift b V)) {x p : Vec3} (hp : p ∈ backwardOmegaLimitSet flow x) :
    ∃ L : ℝ, Tendsto (fun t => driftHead a b V P (backwardOrbit flow x t)) atTop (𝓝 L) ∧
      (backwardOmegaLimitSet flow x = {p} ∨
        ∀ t ≥ 0, driftHead a b V P (backwardOrbit flow x t) < L) := by
  let z := backwardOrbit flow x
  let H := fun t => driftHead a b V P (z t)
  obtain ⟨L, hm, hd, hl, _, _⟩ :=
    drift_head_monotone_and_limit_eq hb hab hsol hsub flow x
  change Monotone H at hm
  change Tendsto H atTop (𝓝 L) at hl
  refine ⟨L, hl, ?_⟩
  by_cases hall : ∀ t ≥ 0, H t < L
  · exact Or.inr hall
  left
  push Not at hall
  obtain ⟨t, ht, hLt⟩ := hall
  have hnear : H =ᶠ[𝓝 (t + 1)] fun _ => L := by
    filter_upwards [lt_mem_nhds (show t < t + 1 by linarith)] with s hs
    exact le_antisymm (hm.ge_of_tendsto hl s) (hLt.trans (hm hs.le))
  have hzero : HasDerivAt H 0 (t + 1) :=
    (hasDerivAt_const (t + 1) L).congr_of_eventuallyEq hnear
  have hvel := (hd (t + 1) (by linarith)).unique hzero
  have hzB : drift b V (z (t + 1)) = 0 :=
    norm_eq_zero.mp (by simpa using (mul_eq_zero.mp hvel).resolve_left (sub_ne_zero.mpr hab.ne'))
  have hfixed := flow_eq_self_of_drift_eq_zero (contDiff_drift b hsol.1) flow hzB
  have hconst (s : ℝ) : z s = z (t + 1) := by
    have heq : -s = (t + 1 - s) + -(t + 1) := by ring
    change flow.Φ (-s) x = _
    rw [heq, flow.h_add]
    exact hfixed _
  have hsubK : backwardOmegaLimitSet flow x ⊆ {z (t + 1)} := by
    intro y hy
    have himg : z '' Ici (0 : ℝ) ⊆ {z (t + 1)} :=
      (image_subset_iff.mpr (fun s _ => hconst s))
    exact closure_minimal himg isClosed_singleton (by simpa using mem_iInter.mp hy (0 : ℕ))
  have hp' : p = z (t + 1) := hsubK hp
  exact hp' ▸ Subset.antisymm hsubK (singleton_subset_iff.mpr (hp' ▸ hp))


/-- Every omega-limit point is visited arbitrarily late to any prescribed tolerance. -/
theorem late_visit {B : Vec3 → Vec3} (flow : CompleteC1Flow B) {x q : Vec3}
    (hq : q ∈ backwardOmegaLimitSet flow x) (T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ t ≥ T, dist (backwardOrbit flow x t) q < ε := by
  obtain ⟨n, hn⟩ := exists_nat_ge T
  have hcl := mem_iInter.mp hq n
  obtain ⟨_, ⟨t, ht, rfl⟩, hnear⟩ := Metric.mem_closure_iff.mp hcl ε hε
  exact ⟨t, hn.trans ht, (dist_comm (backwardOrbit flow x t) q).trans_lt hnear⟩

/-- The first crossing of a level on a compact interval, with explicit control
of the whole interval before the crossing. -/
private theorem first_level {f : ℝ → ℝ} (hf : Continuous f) {a b r : ℝ} (hab : a ≤ b)
    (ha : f a < r) (hb : r ≤ f b) :
    ∃ t ∈ Icc a b, f t = r ∧ ∀ s ∈ Icc a t, f s ≤ r := by
  let S := Icc a b ∩ f ⁻¹' {r}
  obtain ⟨t₀, ht₀, hval⟩ := intermediate_value_Icc hab hf.continuousOn ⟨ha.le, hb⟩
  have hcompact : IsCompact S := isCompact_Icc.inter_right (isClosed_singleton.preimage hf)
  obtain ⟨t, ht, hmin⟩ := hcompact.exists_isMinOn (f := id) ⟨t₀, ht₀, hval⟩ continuous_id.continuousOn
  refine ⟨t, ht.1, ht.2, ?_⟩
  intro s hs
  by_contra! hsgt
  obtain ⟨u, hu, hur⟩ := intermediate_value_Icc hs.1 hf.continuousOn ⟨ha.le, hsgt.le⟩
  have htu : t ≤ u := hmin ⟨⟨hu.1, hu.2.trans (hs.2.trans ht.1.2)⟩, hur⟩
  have hst : s = t := le_antisymm hs.2 (htu.trans hu.2)
  have htr : f t = r := ht.2
  exact (hst ▸ hsgt).ne htr.symm

/-- A quadratic head bound around just one omega-limit point forces the
entire limit set to be a singleton. The radius and the time of entry may
depend on the chosen orbit. -/
theorem singleton_of_local_quadratic_bound {B : Vec3 → Vec3} (flow : CompleteC1Flow B)
    {x q : Vec3} (hq : q ∈ backwardOmegaLimitSet flow x)
    {H : ℝ → ℝ} {L d C R : ℝ} (hd : 0 < d) (hC : 0 < C) (hR : 0 < R)
    (hlim : Tendsto H atTop (𝓝 L)) (hgap : ∀ t ≥ 0, 0 < L - H t)
    (hder : ∀ t ≥ 0, HasDerivAt H (d * ‖B (backwardOrbit flow x t)‖ ^ 2) t)
    (hlocal : ∀ t ≥ 0, dist (backwardOrbit flow x t) q ≤ R →
      L - H t ≤ C * ‖B (backwardOrbit flow x t)‖ ^ 2) :
    backwardOmegaLimitSet flow x = {q} := by
  let z := backwardOrbit flow x
  let c := 2 * Real.sqrt C / d
  have hlim' : Tendsto (fun t => c * Real.sqrt (L - H t)) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto (L - L)).comp (tendsto_const_nhds.sub hlim)
    simpa [Function.comp_def] using h.const_mul c
  apply Subset.antisymm _ (singleton_subset_iff.mpr hq)
  intro y hy
  by_contra hyq
  have hdist : 0 < dist y q := dist_pos.mpr hyq
  let r := min R (dist y q / 4)
  have hr : 0 < r := lt_min hR (by positivity)
  have hrR : r ≤ R := min_le_left _ _
  have hry : r ≤ dist y q / 4 := min_le_right _ _
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hlim'.eventually_lt_const (show 0 < r/4 by positivity))
  obtain ⟨a, ha, hnear⟩ := late_visit flow hq (max 0 T) (show 0 < r/4 by positivity)
  have ha0 := (le_max_left 0 T).trans ha
  obtain ⟨b, hab, hfar⟩ := late_visit flow hy a hr
  have hfar' : r ≤ dist (z b) q := by
    have htri := dist_triangle y (z b) q
    rw [dist_comm y (z b)] at htri
    change dist (z b) y < r at hfar
    linarith
  have hcZ := (continuous_backwardOrbit flow x).dist (continuous_const (y := q))
  obtain ⟨t, ht, hboundary, hstay⟩ := first_level hcZ hab (hnear.trans (by linarith : r/4 < r)) hfar'
  have hadist := displacement_le_of_head_gap (z := z) (v := fun s => -B (z s)) hd hC ht.1
    (fun s _ => hasDerivAt_backwardOrbit flow x s)
    (fun s hs => by simpa [z] using hder s (ha0.trans hs.1))
    (fun s hs => hgap s (ha0.trans hs.1))
    (fun s hs => by simpa [z] using hlocal s (ha0.trans hs.1) ((hstay s hs).trans hrR))
  have hsmall := hT a ((le_max_right 0 T).trans ha)
  change c * Real.sqrt (L - H a) < r/4 at hsmall
  change ‖z t - z a‖ ≤ c * Real.sqrt (L - H a) at hadist
  change dist (z t) q = r at hboundary
  have htri := dist_triangle (z t) (z a) q
  rw [dist_eq_norm (z t) (z a)] at htri
  change dist (z a) q < r/4 at hnear
  linarith


/-- It suffices to derive a quadratic head bound in a ball around one point
of each nonsingleton singular bad limit set. All orbit and first-exit
arguments then follow from M1. -/
theorem rank2_singleton_of_quadratic_tubes {a b : ℝ} (hb : 0 < b) (hab : b < a)
    {V : Vec3 → Vec3} {P : Vec3 → ℝ} (hsol : ProfileSolution a b V P) (hsub : Sublinear V)
    (flow : CompleteC1Flow (drift b V))
    (htubes : ∀ x p : Vec3, IsBadEquilibrium b V p → p ∈ backwardOmegaLimitSet flow x →
      (jac (drift b V) p).det = 0 → backwardOmegaLimitSet flow x ≠ {p} →
      ∀ L : ℝ, (∀ y ∈ backwardOmegaLimitSet flow x, driftHead a b V P y = L) →
        ∃ q ∈ backwardOmegaLimitSet flow x, ∃ C > 0, ∃ R > 0, ∀ y : Vec3, dist y q ≤ R →
          L - driftHead a b V P y ≤ C * ‖drift b V y‖ ^ 2) :
    Rank2SingletonHypothesis b V flow := by
  constructor
  intro x p hbad hp
  by_cases hdet : (jac (drift b V) p).det = 0
  · obtain ⟨L, hlim, hs | hgap⟩ := strict_gap_or_singleton hb hab hsol hsub flow hp
    · exact hs
    by_contra hns
    obtain ⟨L', _, hder, hlim', _, hK⟩ :=
      drift_head_monotone_and_limit_eq hb hab hsol hsub flow x
    have hLL : L' = L := tendsto_nhds_unique hlim' hlim
    subst L'
    obtain ⟨q, hq, C, hC, R, hR, hlocal⟩ := htubes x p hbad hp hdet hns L
      (fun y hy => (hK y hy).2)
    have hKq := singleton_of_local_quadratic_bound flow hq (sub_pos.mpr hab) hC hR hlim
      (fun t ht => sub_pos.mpr (hgap t ht)) hder
      (fun t _ ht => hlocal (backwardOrbit flow x t) ht)
    have hmem : p ∈ ({q} : Set Vec3) := hKq ▸ hp
    have hpq : p = q := hmem
    exact hns (hpq ▸ hKq)
  · exact singleton_of_det_ne_zero hb hab hsol hsub flow hp hdet

end Rank2LimitSet
