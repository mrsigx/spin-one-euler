import C1EulerLiouville.Defs
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open scoped InnerProductSpace NNReal Topology Interval Classical
open Filter Metric Set MeasureTheory

noncomputable section

namespace FlowVariational

abbrev LinOp3 := Vec3 →L[ℝ] Vec3

/-- Clamp `s : ℝ` into `Icc (-T) T` for `0 ≤ T`. -/
def clampIcc {T : ℝ} (hT : 0 ≤ T) (s : ℝ) : Icc (-T) T :=
  ⟨max (-T) (min T s), ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩⟩

theorem continuous_clampIcc {T : ℝ} (hT : 0 ≤ T) : Continuous (clampIcc hT) := by
  unfold clampIcc
  exact Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _

theorem clampIcc_val_eq {T : ℝ} (hT : 0 ≤ T) {s : ℝ} (hs : s ∈ Icc (-T) T) :
    (clampIcc hT s : ℝ) = s := by
  unfold clampIcc
  simp [min_eq_right hs.2, max_eq_right hs.1]

/-- Bielecki integral inequality: `‖∫ s in 0..t, f s‖ ≤ (1 / 2) * exp(2 * k * |t|) * C`. -/
private lemma norm_integral_bielecki_le {k C : ℝ} (hk : 0 < k) (hC : 0 ≤ C) (t : ℝ)
    {f : ℝ → LinOp3} (_hf_cont : Continuous f)
    (hf_bound : ∀ s : ℝ, ‖f s‖ ≤ Real.exp (2 * k * |s|) * k * C) :
    ‖∫ s in (0 : ℝ)..t, f s‖ ≤ (1 / 2) * Real.exp (2 * k * |t|) * C := by
  let _ := hk
  set g : ℝ → ℝ := fun s => Real.exp (2 * k * |s|) * k * C
  have hg_cont : Continuous g := by
    dsimp [g]
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).mul continuous_const).mul
      continuous_const
  by_cases ht : 0 ≤ t
  · have h_le : ‖∫ s in (0 : ℝ)..t, f s‖ ≤ ∫ s in (0 : ℝ)..t, g s :=
      intervalIntegral.norm_integral_le_of_norm_le ht
        (Eventually.of_forall fun s _ => hf_bound s) (hg_cont.intervalIntegrable 0 t)
    have h_eq : ∫ s in (0 : ℝ)..t, g s = ∫ s in (0 : ℝ)..t, Real.exp (2 * k * s) * k * C := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le ht] at hs
      dsimp [g]
      rw [abs_of_nonneg hs.1]
    have h_ftc : ∫ s in (0 : ℝ)..t, Real.exp (2 * k * s) * k * C =
        (1 / 2) * Real.exp (2 * k * t) * C - (1 / 2) * Real.exp (2 * k * 0) * C := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s => (1 / 2) * Real.exp (2 * k * s) * C)
        (f' := fun s => Real.exp (2 * k * s) * k * C)
        (fun s _ => ?_)
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          continuous_const).mul continuous_const |>.intervalIntegrable 0 t)
      have hlin : HasDerivAt (fun τ : ℝ => 2 * k * τ) (2 * k) s := by
        simpa using (hasDerivAt_id s).const_mul (2 * k)
      have hexp := (Real.hasDerivAt_exp (2 * k * s)).comp s hlin
      have hmul := (hexp.const_mul (1 / 2 : ℝ)).mul_const C
      exact hmul.congr_deriv (by ring)
    rw [h_eq, h_ftc, mul_zero, Real.exp_zero] at h_le
    rw [abs_of_nonneg ht]
    linarith
  · have ht' : t ≤ 0 := le_of_not_ge ht
    have hsym_int : ∫ s in t..(0 : ℝ), f s = -(∫ s in (0 : ℝ)..t, f s) :=
      intervalIntegral.integral_symm 0 t
    have hnorm_sym : ‖∫ s in (0 : ℝ)..t, f s‖ = ‖∫ s in t..(0 : ℝ), f s‖ := by
      rw [hsym_int, norm_neg]
    rw [hnorm_sym]
    have h_le : ‖∫ s in t..(0 : ℝ), f s‖ ≤ ∫ s in t..(0 : ℝ), g s :=
      intervalIntegral.norm_integral_le_of_norm_le ht'
        (Eventually.of_forall fun s _ => hf_bound s) (hg_cont.intervalIntegrable t 0)
    have h_eq : ∫ s in t..(0 : ℝ), g s = ∫ s in t..(0 : ℝ), Real.exp (-2 * k * s) * k * C := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le ht'] at hs
      dsimp [g]
      rw [abs_of_nonpos hs.2]
      have hexp_eq : 2 * k * -s = -2 * k * s := by ring
      rw [hexp_eq]
    have h_ftc : ∫ s in t..(0 : ℝ), Real.exp (-2 * k * s) * k * C =
        (-(1 / 2) * Real.exp (-2 * k * 0) * C) - (-(1 / 2) * Real.exp (-2 * k * t) * C) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s => -(1 / 2) * Real.exp (-2 * k * s) * C)
        (f' := fun s => Real.exp (-2 * k * s) * k * C)
        (fun s _ => ?_)
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          continuous_const).mul continuous_const |>.intervalIntegrable t 0)
      have hlin : HasDerivAt (fun τ : ℝ => -2 * k * τ) (-2 * k) s := by
        simpa using (hasDerivAt_id s).const_mul (-2 * k)
      have hexp := (Real.hasDerivAt_exp (-2 * k * s)).comp s hlin
      have hmul := (hexp.const_mul (-(1 / 2 : ℝ))).mul_const C
      exact hmul.congr_deriv (by ring)
    rw [h_eq, h_ftc, mul_zero, Real.exp_zero] at h_le
    rw [abs_of_nonpos ht']
    have heq_neg : -2 * k * t = 2 * k * -t := by ring
    rw [heq_neg] at h_le
    linarith

/-- Continuity of `(t, x) ↦ ∫ s in 0..t, H (s, x)` when `H : ℝ × X → E` is continuous. -/
private lemma continuous_parametric_integral_zero {X : Type*} [MetricSpace X] [CompactSpace X]
    {T : ℝ} (hT : 0 < T) {H : ℝ × X → LinOp3} (hH : Continuous H) :
    Continuous (fun p : Icc (-T) T × X => ∫ s in (0 : ℝ)..(p.1 : ℝ), H (s, p.2)) := by
  rw [Metric.continuous_iff]
  intro p₀ ε hε
  set box : Set (ℝ × X) := Icc (-T) T ×ˢ (univ : Set X)
  have hbox_comp : IsCompact box := isCompact_Icc.prod isCompact_univ
  have hH_uc : UniformContinuousOn H box := hbox_comp.uniformContinuousOn_of_continuous hH.continuousOn
  have hH_bdd : ∃ M : ℝ, 0 < M ∧ ∀ q ∈ box, ‖H q‖ ≤ M := by
    rcases (hbox_comp.image hH.norm).bddAbove with ⟨M₀, hM₀⟩
    refine ⟨max 0 M₀ + 1, by positivity, fun q hq => ?_⟩
    have hm := hM₀ ⟨q, hq, rfl⟩
    linarith [le_max_right (0 : ℝ) M₀]
  rcases hH_bdd with ⟨M, hM_pos, hM⟩
  rcases Metric.uniformContinuousOn_iff.mp hH_uc (ε / (2 * (T + 1))) (by positivity) with
    ⟨δ₁, hδ₁_pos, hδ₁⟩
  set δ₂ : ℝ := ε / (2 * M)
  have hδ₂_pos : 0 < δ₂ := by positivity
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun p hp => ?_⟩
  have hdist_t : |(p.1 : ℝ) - (p₀.1 : ℝ)| < δ₂ :=
    lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hp (min_le_right _ _))
  have hdist_x : dist p.2 p₀.2 < δ₁ :=
    lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hp (min_le_left _ _))
  have hint2 : IntervalIntegrable (fun s => H (s, p.2)) volume (p₀.1 : ℝ) (p.1 : ℝ) :=
    (hH.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
  have hint3 : IntervalIntegrable (fun s => H (s, p.2)) volume 0 (p₀.1 : ℝ) :=
    (hH.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
  have hint4 : IntervalIntegrable (fun s => H (s, p₀.2)) volume 0 (p₀.1 : ℝ) :=
    (hH.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
  have hsplit : (∫ s in (0 : ℝ)..(p.1 : ℝ), H (s, p.2)) -
      (∫ s in (0 : ℝ)..(p₀.1 : ℝ), H (s, p₀.2)) =
      (∫ s in (p₀.1 : ℝ)..(p.1 : ℝ), H (s, p.2)) +
      (∫ s in (0 : ℝ)..(p₀.1 : ℝ), (H (s, p.2) - H (s, p₀.2))) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint3 hint2,
      intervalIntegral.integral_sub hint3 hint4]
    abel
  rw [dist_eq_norm, hsplit]
  have hterm1 : ‖∫ s in (p₀.1 : ℝ)..(p.1 : ℝ), H (s, p.2)‖ ≤ M * |(p.1 : ℝ) - (p₀.1 : ℝ)| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
    have hs_box : s ∈ Icc (-T) T :=
      (uIoc_subset_uIcc.trans (uIcc_subset_Icc p₀.1.2 p.1.2)) hs
    exact hM (s, p.2) ⟨hs_box, trivial⟩
  have hterm2 : ‖∫ s in (0 : ℝ)..(p₀.1 : ℝ), (H (s, p.2) - H (s, p₀.2))‖ ≤
      (ε / (2 * (T + 1))) * |(p₀.1 : ℝ) - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
    have hs_box : s ∈ Icc (-T) T := by
      have h0 : (0 : ℝ) ∈ Icc (-T) T := ⟨by linarith, by linarith⟩
      exact (uIoc_subset_uIcc.trans (uIcc_subset_Icc h0 p₀.1.2)) hs
    have hd := hδ₁ (s, p.2) ⟨hs_box, trivial⟩ (s, p₀.2) ⟨hs_box, trivial⟩ (by
      rw [Prod.dist_eq, dist_self]
      exact max_lt hδ₁_pos hdist_x)
    rw [dist_eq_norm] at hd
    exact hd.le
  have habs_p0 : |(p₀.1 : ℝ) - 0| ≤ T := by
    rw [sub_zero, abs_le]
    exact p₀.1.2
  have h1_lt : M * |(p.1 : ℝ) - (p₀.1 : ℝ)| < ε / 2 := by
    have hm := mul_lt_mul_of_pos_left hdist_t hM_pos
    dsimp [δ₂] at hm
    have heq : M * (ε / (2 * M)) = ε / 2 := by field_simp [hM_pos.ne']
    linarith
  have h2_lt : (ε / (2 * (T + 1))) * |(p₀.1 : ℝ) - 0| < ε / 2 := by
    have hle := mul_le_mul_of_nonneg_left habs_p0 (by positivity : 0 ≤ ε / (2 * (T + 1)))
    have hlt : (ε / (2 * (T + 1))) * T < (ε / (2 * (T + 1))) * (T + 1) :=
      mul_lt_mul_of_pos_left (by linarith) (by positivity)
    have heq : (ε / (2 * (T + 1))) * (T + 1) = ε / 2 := by field_simp [(by positivity : (0 : ℝ) < T + 1).ne']
    linarith
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- Complete `C^1` local-box flow and variational derivative for a globally bounded `C^1` vector field `G`. -/
theorem exists_box_c1_flow {G : Vec3 → Vec3} (hG : ContDiff ℝ 1 G)
    {L K : ℝ≥0} (hK_pos : (0 : ℝ) < K)
    (hL : ∀ y : Vec3, ‖G y‖ ≤ L)
    (hK : ∀ y : Vec3, ‖fderiv ℝ G y‖ ≤ K)
    (hLip : LipschitzWith K G)
    (hUC : UniformContinuous (fderiv ℝ G))
    {R T : ℝ} (hR : 0 < R) (hT : 0 < T) :
    ∃ (α : Vec3 → ℝ → Vec3) (Y : ℝ → Vec3 → LinOp3),
      (∀ x ∈ closedBall (0 : Vec3) R, α x 0 = x ∧
        ContinuousOn (α x) (Icc (-(T + 1)) (T + 1)) ∧
        ∀ t ∈ Ioo (-(T + 1)) (T + 1), HasDerivAt (α x) (G (α x t)) t) ∧
      ContinuousOn (fun p : ℝ × Vec3 => α p.2 p.1) (Icc (-T) T ×ˢ closedBall (0 : Vec3) R) ∧
      ContinuousOn (fun p : ℝ × Vec3 => Y p.1 p.2) (Icc (-T) T ×ˢ closedBall (0 : Vec3) R) ∧
      (∀ x ∈ ball (0 : Vec3) R, ∀ t ∈ Ioo (-T) T, HasFDerivAt (fun y => α y t) (Y t x) x) ∧
      (∀ x ∈ closedBall (0 : Vec3) R, ∀ t ∈ Ioo (-T) T,
        HasDerivAt (fun s => Y s x) ((fderiv ℝ G (α x t)).comp (Y t x)) t) := by
  -- 1. Picard-Lindelöf on `Icc (-(T + 1)) (T + 1)` and `closedBall 0 R`
  set T₁ : ℝ := T + 1
  have hT₁_pos : 0 < T₁ := by positivity
  set t₀ : Icc (-T₁) T₁ := ⟨0, by linarith, by linarith⟩
  set r_nn : ℝ≥0 := ⟨R, hR.le⟩
  set T₁_nn : ℝ≥0 := ⟨T₁, hT₁_pos.le⟩
  set a_nn : ℝ≥0 := r_nn + L * T₁_nn + 1
  have hpl : IsPicardLindelof (fun _ : ℝ => G) t₀ 0 a_nn r_nn L K := {
    lipschitzOnWith := fun _ _ => hLip.lipschitzOnWith
    continuousOn := fun _ _ => continuousOn_const
    norm_le := fun _ _ y _ => hL y
    mul_max_le := by
      have hmax : max (T₁ - (t₀ : ℝ)) ((t₀ : ℝ) - -T₁) = T₁ := by
        change max (T₁ - 0) (0 - -T₁) = T₁
        simp
      rw [hmax]
      have hsub : (a_nn : ℝ) - (r_nn : ℝ) = (L : ℝ) * T₁ + 1 := by
        change (R + (L : ℝ) * T₁ + 1) - R = (L : ℝ) * T₁ + 1
        ring
      rw [hsub]
      change (L : ℝ) * T₁ ≤ (L : ℝ) * T₁ + 1
      linarith
  }
  rcases hpl.exists_forall_mem_closedBall_eq_hasDerivWithinAt_lipschitzOnWith with
    ⟨α, hα_ode_w, L', hα_lip_x⟩
  have hα_ode : ∀ x ∈ closedBall (0 : Vec3) R, α x 0 = x ∧
      ContinuousOn (α x) (Icc (-T₁) T₁) ∧
      ∀ t ∈ Ioo (-T₁) T₁, HasDerivAt (α x) (G (α x t)) t := by
    intro x hx
    have hx' : x ∈ closedBall (0 : Vec3) r_nn := hx
    rcases hα_ode_w x hx' with ⟨h0, hw⟩
    refine ⟨h0, fun t ht => (hw t ht).continuousWithinAt, fun t ht => ?_⟩
    exact (hw t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hα_lip_t : ∀ x ∈ closedBall (0 : Vec3) R, LipschitzOnWith L (α x) (Icc (-T₁) T₁) := by
    intro x hx
    exact (convex_Icc (-T₁) T₁).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun t ht => (hα_ode_w x hx).2 t ht)
      (fun t _ => by rw [← NNReal.coe_le_coe]; exact hL (α x t))
  have hα_joint_T1 : ContinuousOn (fun p : ℝ × Vec3 => α p.2 p.1)
      (Icc (-T₁) T₁ ×ˢ closedBall (0 : Vec3) R) := by
    rw [Metric.continuousOn_iff]
    intro p hp ε hε
    set M_lip : ℝ := (L : ℝ) + (L' : ℝ) + 1
    have hM_lip_pos : 0 < M_lip := by positivity
    refine ⟨ε / M_lip, div_pos hε hM_lip_pos, fun q hq hpq => ?_⟩
    have hd1 : dist (α q.2 q.1) (α q.2 p.1) ≤ (L : ℝ) * dist q.1 p.1 :=
      (hα_lip_t q.2 hq.2).dist_le_mul q.1 hq.1 p.1 hp.1
    have hd2 : dist (α q.2 p.1) (α p.2 p.1) ≤ (L' : ℝ) * dist q.2 p.2 :=
      (hα_lip_x p.1 hp.1).dist_le_mul q.2 hq.2 p.2 hp.2
    have hdt : dist q.1 p.1 < ε / M_lip := lt_of_le_of_lt (le_max_left _ _) hpq
    have hdx : dist q.2 p.2 < ε / M_lip := lt_of_le_of_lt (le_max_right _ _) hpq
    have htri := dist_triangle (α q.2 q.1) (α q.2 p.1) (α p.2 p.1)
    have hsum : (L : ℝ) * dist q.1 p.1 + (L' : ℝ) * dist q.2 p.2 < M_lip * (ε / M_lip) := by
      dsimp [M_lip]
      nlinarith [dist_nonneg (x := q.1) (y := p.1), dist_nonneg (x := q.2) (y := p.2),
        NNReal.coe_nonneg L, NNReal.coe_nonneg L', div_pos hε hM_lip_pos]
    rw [mul_div_cancel₀ _ hM_lip_pos.ne'] at hsum
    linarith
  have hα_joint : ContinuousOn (fun p : ℝ × Vec3 => α p.2 p.1)
      (Icc (-T) T ×ˢ closedBall (0 : Vec3) R) :=
    hα_joint_T1.mono (Set.prod_mono
      (Icc_subset_Icc (by dsimp [T₁]; linarith) (by dsimp [T₁]; linarith)) Subset.rfl)

  -- 2. Bielecki contraction on `C(Icc (-T) T × closedBall 0 R, LinOp3)`
  let TDom := Icc (-T) T
  let XDom := closedBall (0 : Vec3) R
  let KDom := TDom × XDom
  have : CompactSpace TDom := isCompact_iff_compactSpace.mp isCompact_Icc
  have : CompactSpace XDom := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 R)
  have : Nonempty TDom := ⟨⟨0, by linarith, by linarith⟩⟩
  have : Nonempty XDom := ⟨⟨0, mem_closedBall_self hR.le⟩⟩
  set w : ℝ → ℝ := fun t => Real.exp (2 * (K : ℝ) * |t|)
  have hw_pos : ∀ t : ℝ, 0 < w t := fun _ => Real.exp_pos _
  have hw_cont : Continuous w :=
    Real.continuous_exp.comp (continuous_const.mul continuous_abs)
  have hα_clamped_cont : Continuous (fun q : ℝ × XDom => α q.2.1 (clampIcc hT.le q.1 : ℝ)) := by
    have hsub : ∀ q : ℝ × XDom, ((clampIcc hT.le q.1 : ℝ), q.2.1) ∈
        Icc (-T₁) T₁ ×ˢ closedBall (0 : Vec3) R := fun q =>
      ⟨Icc_subset_Icc (by dsimp [T₁]; linarith) (by dsimp [T₁]; linarith) (clampIcc hT.le q.1).2,
        q.2.2⟩
    exact hα_joint_T1.comp_continuous
      (((continuous_subtype_val.comp ((continuous_clampIcc hT.le).comp continuous_fst))).prodMk
        (continuous_subtype_val.comp continuous_snd)) hsub
  have hDG_cont : Continuous (fderiv ℝ G) := hG.continuous_fderiv one_ne_zero
  set H_ker : C(KDom, LinOp3) → ℝ × XDom → LinOp3 := fun Z q =>
    w q.1 • ((fderiv ℝ G (α q.2.1 (clampIcc hT.le q.1 : ℝ))).comp (Z (clampIcc hT.le q.1, q.2)))
  have hH_cont : ∀ Z : C(KDom, LinOp3), Continuous (H_ker Z) := by
    intro Z
    refine Continuous.smul (hw_cont.comp continuous_fst) ?_
    refine Continuous.clm_comp (hDG_cont.comp hα_clamped_cont) ?_
    exact Z.continuous.comp ((continuous_clampIcc hT.le).prodMap continuous_id)
  set S_map : C(KDom, LinOp3) → C(KDom, LinOp3) := fun Z =>
    ⟨fun p => (w (p.1 : ℝ))⁻¹ •
      (ContinuousLinearMap.id ℝ Vec3 + ∫ s in (0 : ℝ)..(p.1 : ℝ), H_ker Z (s, p.2)),
      Continuous.smul
        ((hw_cont.comp (continuous_subtype_val.comp continuous_fst)).inv₀ fun _ => (hw_pos _).ne')
        (continuous_const.add (continuous_parametric_integral_zero hT (hH_cont Z)))⟩
  have hS_contract : ContractingWith (1 / 2 : ℝ≥0) S_map := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun Z₁ Z₂ => ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    change ‖S_map Z₁ - S_map Z₂‖ ≤ (1 / 2 : ℝ) * ‖Z₁ - Z₂‖
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro p
    change ‖(S_map Z₁) p - (S_map Z₂) p‖ ≤ (1 / 2 : ℝ) * ‖Z₁ - Z₂‖
    have hint1 : IntervalIntegrable (fun s => H_ker Z₁ (s, p.2)) volume 0 (p.1 : ℝ) :=
      ((hH_cont Z₁).comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun s => H_ker Z₂ (s, p.2)) volume 0 (p.1 : ℝ) :=
      ((hH_cont Z₂).comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
    have hdiff_eq : (S_map Z₁) p - (S_map Z₂) p =
        (w (p.1 : ℝ))⁻¹ • ∫ s in (0 : ℝ)..(p.1 : ℝ), (H_ker Z₁ (s, p.2) - H_ker Z₂ (s, p.2)) := by
      dsimp [S_map]
      rw [← smul_sub, add_sub_add_left_eq_sub, intervalIntegral.integral_sub hint1 hint2]
    rw [hdiff_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hw_pos _).le)]
    have h_int_bound : ‖∫ s in (0 : ℝ)..(p.1 : ℝ), (H_ker Z₁ (s, p.2) - H_ker Z₂ (s, p.2))‖ ≤
        (1 / 2) * w (p.1 : ℝ) * ‖Z₁ - Z₂‖ := by
      refine norm_integral_bielecki_le hK_pos (norm_nonneg (Z₁ - Z₂)) (p.1 : ℝ)
        (((hH_cont Z₁).sub (hH_cont Z₂)).comp (continuous_id.prodMk continuous_const)) (fun s => ?_)
      have hsub_ker : H_ker Z₁ (s, p.2) - H_ker Z₂ (s, p.2) =
          w s • ((fderiv ℝ G (α p.2.1 (clampIcc hT.le s : ℝ))).comp
            ((Z₁ - Z₂) (clampIcc hT.le s, p.2))) := by
        dsimp [H_ker]
        rw [← smul_sub]
        congr 1
        ext v
        simp [sub_apply]
      rw [hsub_ker, norm_smul, Real.norm_of_nonneg (hw_pos s).le]
      have hop : ‖(fderiv ℝ G (α p.2.1 (clampIcc hT.le s : ℝ))).comp
          ((Z₁ - Z₂) (clampIcc hT.le s, p.2))‖ ≤ (K : ℝ) * ‖Z₁ - Z₂‖ := by
        calc
          _ ≤ ‖fderiv ℝ G (α p.2.1 (clampIcc hT.le s : ℝ))‖ *
              ‖(Z₁ - Z₂) (clampIcc hT.le s, p.2)‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ (K : ℝ) * ‖Z₁ - Z₂‖ :=
            mul_le_mul (hK _) (ContinuousMap.norm_coe_le_norm (Z₁ - Z₂) _)
              (norm_nonneg _) (NNReal.coe_nonneg K)
      calc
        w s * ‖(fderiv ℝ G (α p.2.1 (clampIcc hT.le s : ℝ))).comp
            ((Z₁ - Z₂) (clampIcc hT.le s, p.2))‖ ≤ w s * ((K : ℝ) * ‖Z₁ - Z₂‖) :=
          mul_le_mul_of_nonneg_left hop (hw_pos s).le
        _ = Real.exp (2 * (K : ℝ) * |s|) * (K : ℝ) * ‖Z₁ - Z₂‖ := by dsimp [w]; ring
    have hm := mul_le_mul_of_nonneg_left h_int_bound (inv_nonneg.mpr (hw_pos (p.1 : ℝ)).le)
    rwa [← mul_assoc, ← mul_assoc, mul_comm (w (p.1 : ℝ))⁻¹ (1 / 2),
      mul_assoc (1 / 2), inv_mul_cancel₀ (hw_pos (p.1 : ℝ)).ne', mul_one] at hm
  rcases hS_contract.exists_fixedPoint 0 (edist_ne_top _ _) with ⟨Z_star, hZ_fix, -⟩
  set Y : ℝ → Vec3 → LinOp3 := fun t x =>
    if hx : x ∈ closedBall (0 : Vec3) R then
      w t • Z_star (clampIcc hT.le t, ⟨x, hx⟩)
    else 0
  have hY_eq_int : ∀ x (hx : x ∈ closedBall (0 : Vec3) R), ∀ t ∈ Icc (-T) T,
      Y t x = ContinuousLinearMap.id ℝ Vec3 +
        ∫ s in (0 : ℝ)..t, (fderiv ℝ G (α x s)).comp (Y s x) := by
    intro x hx t ht
    have hfix_p := congrArg (fun F : C(KDom, LinOp3) => F (⟨t, ht⟩, ⟨x, hx⟩)) hZ_fix
    dsimp [S_map] at hfix_p
    have hsmul := congrArg (fun A : LinOp3 => w t • A) hfix_p
    rw [smul_smul, mul_inv_cancel₀ (hw_pos t).ne', one_smul] at hsmul
    have hY_tx : Y t x = w t • Z_star (⟨t, ht⟩, ⟨x, hx⟩) := by
      have hceq : clampIcc hT.le t = ⟨t, ht⟩ := Subtype.ext (clampIcc_val_eq hT.le ht)
      dsimp [Y]
      rw [dif_pos hx, hceq]
    rw [hY_tx, ← hsmul]
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    have h0_mem : (0 : ℝ) ∈ Icc (-T) T := ⟨by linarith, by linarith⟩
    have hs_mem : s ∈ Icc (-T) T := uIcc_subset_Icc h0_mem ht hs
    dsimp [H_ker, Y]
    rw [dif_pos hx, clampIcc_val_eq hT.le hs_mem]
    ext v
    simp [smul_apply]
  have hY_zero : ∀ x ∈ closedBall (0 : Vec3) R, Y 0 x = ContinuousLinearMap.id ℝ Vec3 := by
    intro x hx
    rw [hY_eq_int x hx 0 ⟨by linarith, by linarith⟩, intervalIntegral.integral_same, add_zero]
  have hY_cont : ContinuousOn (fun p : ℝ × Vec3 => Y p.1 p.2)
      (Icc (-T) T ×ˢ closedBall (0 : Vec3) R) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h_res : (Icc (-T) T ×ˢ closedBall (0 : Vec3) R).domRestrict (fun p : ℝ × Vec3 => Y p.1 p.2) =
        fun q => w q.1.1 • Z_star (clampIcc hT.le q.1.1, ⟨q.1.2, q.2.2⟩) := by
      funext q
      dsimp [Set.domRestrict, Y]
      rw [dif_pos q.2.2]
    rw [h_res]
    refine Continuous.smul (hw_cont.comp (continuous_fst.comp continuous_subtype_val)) ?_
    refine Z_star.continuous.comp (Continuous.prodMk ?_ ?_)
    · exact (continuous_clampIcc hT.le).comp (continuous_fst.comp continuous_subtype_val)
    · exact Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) fun q => q.2.2
  have hY_var_ode : ∀ x ∈ closedBall (0 : Vec3) R, ∀ t ∈ Ioo (-T) T,
      HasDerivAt (fun s => Y s x) ((fderiv ℝ G (α x t)).comp (Y t x)) t := by
    intro x hx t ht
    set F_int : ℝ → LinOp3 := fun s =>
      (fderiv ℝ G (α x (clampIcc hT.le s : ℝ))).comp
        (w s • Z_star (clampIcc hT.le s, ⟨x, hx⟩))
    have hF_cont : Continuous F_int := by
      dsimp [F_int]
      refine Continuous.clm_comp ?_ (hw_cont.smul (Z_star.continuous.comp
        ((continuous_clampIcc hT.le).prodMk continuous_const)))
      have hα_s : Continuous (fun s : ℝ => α x (clampIcc hT.le s : ℝ)) :=
        (hα_ode x hx).2.1.comp_continuous (continuous_subtype_val.comp (continuous_clampIcc hT.le))
          fun s => Icc_subset_Icc (by dsimp [T₁]; linarith) (by dsimp [T₁]; linarith)
            (clampIcc hT.le s).2
      exact hDG_cont.comp hα_s
    have h_ftc : HasDerivAt (fun s => ContinuousLinearMap.id ℝ Vec3 + ∫ τ in (0 : ℝ)..s, F_int τ)
        (F_int t) t := by
      simpa using (intervalIntegral.integral_hasDerivAt_right (hF_cont.intervalIntegrable 0 t)
        (hF_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hF_cont.continuousAt).const_add
        (ContinuousLinearMap.id ℝ Vec3)
    have hFt_eq : F_int t = (fderiv ℝ G (α x t)).comp (Y t x) := by
      dsimp [F_int, Y]
      rw [dif_pos hx, clampIcc_val_eq hT.le (Ioo_subset_Icc_self ht)]
    rw [hFt_eq] at h_ftc
    refine h_ftc.congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    rw [hY_eq_int x hx s hs]
    congr 1
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    have h0_mem : (0 : ℝ) ∈ Icc (-T) T := ⟨by linarith, by linarith⟩
    have hτ_mem : τ ∈ Icc (-T) T := uIcc_subset_Icc h0_mem hs hτ
    dsimp [F_int, Y]
    rw [dif_pos hx, clampIcc_val_eq hT.le hτ_mem]

  -- 3. Difference-quotient Grönwall for `HasFDerivAt (fun y => α y t) (Y t x) x`
  have h_fderiv : ∀ x ∈ ball (0 : Vec3) R, ∀ t ∈ Ioo (-T) T,
      HasFDerivAt (fun y => α y t) (Y t x) x := by
    intro x hx_ball t ht
    rw [mem_ball, dist_zero_right] at hx_ball
    have hx_cl : x ∈ closedBall (0 : Vec3) R := by
      rw [mem_closedBall, dist_zero_right]; exact hx_ball.le
    rw [hasFDerivAt_iff_tendsto, Metric.tendsto_nhds_nhds]
    intro ε hε
    set T' : ℝ := (|t| + T) / 2
    have hT'_nonneg : 0 ≤ T' := by positivity
    let _ := hT'_nonneg
    have ht_in_T' : t ∈ Icc (-T') T' := by
      have habs : |t| < T := abs_lt.mpr ht
      exact ⟨by dsimp [T']; linarith [neg_abs_le t], by dsimp [T']; linarith [le_abs_self t]⟩
    have hT'_lt_T : T' < T := by
      have habs : |t| < T := abs_lt.mpr ht
      dsimp [T']; linarith
    set C_gron : ℝ := (((L' : ℝ) + 1) / (K : ℝ)) * (Real.exp ((K : ℝ) * T) + 1) + 1
    have hC_gron_pos : 0 < C_gron := by positivity
    set ε' : ℝ := ε / (2 * C_gron)
    have hε'_pos : 0 < ε' := by positivity
    rcases Metric.uniformContinuous_iff.mp hUC ε' hε'_pos with ⟨η, hη_pos, hη⟩
    set δ : ℝ := min ((R - ‖x‖) / 2) (η / ((L' : ℝ) + 1))
    have hδ_pos : 0 < δ := lt_min (by linarith) (by positivity)
    refine ⟨δ, hδ_pos, fun x' hx'_dist => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))]
    by_cases hxeq : x' = x
    · subst hxeq
      simp [hε]
    · set h : Vec3 := x' - x
      have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxeq)
      have hh_lt_δ : ‖h‖ < δ := by simpa [h, dist_eq_norm] using hx'_dist
      have hx'_cl : x' ∈ closedBall (0 : Vec3) R := by
        rw [mem_closedBall, dist_zero_right]
        have htri := norm_le_insert' x' x
        have h1 : ‖h‖ < (R - ‖x‖) / 2 := lt_of_lt_of_le hh_lt_δ (min_le_left _ _)
        dsimp [h] at h1
        linarith
      set Δ : ℝ → Vec3 := fun s => α x' s - α x s - (Y s x) h
      set Δ' : ℝ → Vec3 := fun s => G (α x' s) - G (α x s) - (fderiv ℝ G (α x s)) ((Y s x) h)
      have hΔ0 : Δ 0 = 0 := by
        dsimp [Δ, h]
        rw [(hα_ode x' hx'_cl).1, (hα_ode x hx_cl).1, hY_zero x hx_cl, ContinuousLinearMap.id_apply]
        abel
      have hΔ_deriv : ∀ s ∈ Icc (-T') T', HasDerivAt Δ (Δ' s) s := by
        intro s hs
        have hs_T : s ∈ Ioo (-T) T := ⟨by linarith [hs.1], by linarith [hs.2]⟩
        have hs_T1 : s ∈ Ioo (-T₁) T₁ := ⟨by dsimp [T₁]; linarith [hs_T.1], by dsimp [T₁]; linarith [hs_T.2]⟩
        have hd1 := (hα_ode x' hx'_cl).2.2 s hs_T1
        have hd2 := (hα_ode x hx_cl).2.2 s hs_T1
        have hd3 := (hY_var_ode x hx_cl s hs_T).clm_apply (hasDerivAt_const s h)
        have hd3' : HasDerivAt (fun τ => (Y τ x) h) ((fderiv ℝ G (α x s)) ((Y s x) h)) s := by
          simpa using hd3
        exact (hd1.sub hd2).sub hd3'
      have hΔ_cont : ContinuousOn Δ (Icc (-T') T') :=
        fun s hs => (hΔ_deriv s hs).continuousAt.continuousWithinAt
      have hΔ'_bound : ∀ s ∈ Icc (-T') T',
          ‖Δ' s‖ ≤ (K : ℝ) * ‖Δ s‖ + ε' * ((L' : ℝ) + 1) * ‖h‖ := by
        intro s hs
        have hs_T1 : s ∈ Icc (-T₁) T₁ := ⟨by dsimp [T₁]; linarith [hs.1, hT'_lt_T], by dsimp [T₁]; linarith [hs.2, hT'_lt_T]⟩
        set p := α x s
        set q := α x' s
        have hpq_le : ‖q - p‖ ≤ (L' : ℝ) * ‖h‖ := by
          simpa [p, q, h, dist_eq_norm] using (hα_lip_x s hs_T1).dist_le_mul x' hx'_cl x hx_cl
        have hpq_lt_η : ‖q - p‖ < η := by
          have h1 : ‖h‖ < η / ((L' : ℝ) + 1) := lt_of_lt_of_le hh_lt_δ (min_le_right _ _)
          have hm := (lt_div_iff₀ (by positivity : 0 < (L' : ℝ) + 1)).mp h1
          linarith [hh_pos]
        set g_lin : Vec3 → Vec3 := fun z => G z - (fderiv ℝ G p) z
        have hg_rem : ‖g_lin q - g_lin p‖ ≤ ε' * ‖q - p‖ := by
          refine (convex_closedBall p ‖q - p‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
            (f' := fun z => fderiv ℝ G z - fderiv ℝ G p)
            (fun z _ => (((hG.differentiable one_ne_zero z).hasFDerivAt).sub
              (fderiv ℝ G p).hasFDerivAt).hasFDerivWithinAt)
            (fun z hz => ?_) (mem_closedBall_self (norm_nonneg _))
            (by rw [mem_closedBall, dist_eq_norm])
          rw [mem_closedBall] at hz
          exact (dist_eq_norm (fderiv ℝ G z) (fderiv ℝ G p) ▸ hη (lt_of_le_of_lt hz hpq_lt_η)).le
        have hsplit_Δ' : Δ' s = (g_lin q - g_lin p) + (fderiv ℝ G p) (Δ s) := by
          dsimp [Δ', Δ, g_lin, p, q]
          simp only [map_sub]
          abel
        rw [hsplit_Δ']
        have hterm1 : ‖g_lin q - g_lin p‖ ≤ ε' * ((L' : ℝ) + 1) * ‖h‖ := by
          have hm := mul_le_mul_of_nonneg_left hpq_le hε'_pos.le
          nlinarith [hh_pos, hε'_pos]
        have hterm2 : ‖(fderiv ℝ G p) (Δ s)‖ ≤ (K : ℝ) * ‖Δ s‖ := by
          calc
            ‖(fderiv ℝ G p) (Δ s)‖ ≤ ‖fderiv ℝ G p‖ * ‖Δ s‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ (K : ℝ) * ‖Δ s‖ := mul_le_mul_of_nonneg_right (hK p) (norm_nonneg _)
        exact (norm_add_le _ _).trans (by linarith)
      set E_eps : ℝ := ε' * ((L' : ℝ) + 1) * ‖h‖
      have h_gron_mono : ∀ u : ℝ, u ≤ T' →
          gronwallBound 0 (K : ℝ) E_eps u ≤ gronwallBound 0 (K : ℝ) E_eps T' := by
        intro u hu
        rw [gronwallBound_of_K_ne_0 hK_pos.ne']
        dsimp only
        simp only [zero_mul, zero_add, div_eq_mul_inv]
        have hexp_le : Real.exp ((K : ℝ) * u) ≤ Real.exp ((K : ℝ) * T') :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu hK_pos.le)
        have hE_nn : 0 ≤ E_eps * (K : ℝ)⁻¹ := by dsimp [E_eps]; positivity
        nlinarith
      have hΔ_gron : ‖Δ t‖ ≤ gronwallBound 0 (K : ℝ) E_eps T' := by
        by_cases ht0 : 0 ≤ t
        · have hbound_t := norm_le_gronwallBound_of_norm_deriv_right_le
            (a := 0) (b := T') (δ := 0) (K := (K : ℝ)) (ε := E_eps)
            (hΔ_cont.mono (Icc_subset_Icc_left (by linarith)))
            (fun s hs => (hΔ_deriv s ⟨by linarith [hs.1], hs.2.le⟩).hasDerivWithinAt)
            (by simp [hΔ0])
            (fun s hs => hΔ'_bound s ⟨by linarith [hs.1], hs.2.le⟩)
            t ⟨ht0, ht_in_T'.2⟩
          rw [sub_zero] at hbound_t
          exact hbound_t.trans (h_gron_mono t ht_in_T'.2)
        · have hmt : MapsTo Neg.neg (Icc 0 T') (Icc (-T') T') :=
            fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
          have hbound_neg := norm_le_gronwallBound_of_norm_deriv_right_le
            (f := fun τ => Δ (-τ)) (f' := fun τ => -Δ' (-τ))
            (a := 0) (b := T') (δ := 0) (K := (K : ℝ)) (ε := E_eps)
            (hΔ_cont.comp continuousOn_neg hmt)
            (fun s hs => by
              have hc := (hΔ_deriv (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_neg s)
              exact (hc.congr_deriv (by simp)).hasDerivWithinAt)
            (by simp [hΔ0])
            (fun s hs => by simpa using hΔ'_bound (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩)
            (-t) ⟨by linarith [lt_of_not_ge ht0], by linarith [ht_in_T'.1]⟩
          rw [neg_neg, sub_zero] at hbound_neg
          exact hbound_neg.trans (h_gron_mono (-t) (by linarith [ht_in_T'.1]))
      have hgron_eval : gronwallBound 0 (K : ℝ) E_eps T' ≤ (ε / 2) * ‖h‖ := by
        rw [gronwallBound_of_K_ne_0 hK_pos.ne']
        dsimp only
        rw [zero_mul, zero_add]
        have hexp_le : Real.exp ((K : ℝ) * T') ≤ Real.exp ((K : ℝ) * T) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hT'_lt_T.le hK_pos.le)
        have h1 : E_eps / (K : ℝ) * (Real.exp ((K : ℝ) * T') - 1) ≤
            ε' * (((L' : ℝ) + 1) / (K : ℝ) * (Real.exp ((K : ℝ) * T) + 1)) * ‖h‖ := by
          dsimp [E_eps]
          have hdiv_pos : 0 < ε' * ((L' : ℝ) + 1) * ‖h‖ / (K : ℝ) := by positivity
          have hrew : ε' * ((L' : ℝ) + 1) * ‖h‖ / (K : ℝ) * (Real.exp ((K : ℝ) * T') - 1) ≤
              ε' * ((L' : ℝ) + 1) * ‖h‖ / (K : ℝ) * (Real.exp ((K : ℝ) * T) + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) hdiv_pos.le
          have heq : ε' * ((L' : ℝ) + 1) * ‖h‖ / (K : ℝ) * (Real.exp ((K : ℝ) * T) + 1) =
              ε' * (((L' : ℝ) + 1) / (K : ℝ) * (Real.exp ((K : ℝ) * T) + 1)) * ‖h‖ := by ring
          linarith
        have h2 : ε' * (((L' : ℝ) + 1) / (K : ℝ) * (Real.exp ((K : ℝ) * T) + 1)) ≤ ε / 2 := by
          have hlt_c : ((L' : ℝ) + 1) / (K : ℝ) * (Real.exp ((K : ℝ) * T) + 1) ≤ C_gron := by
            dsimp [C_gron]; linarith
          have hm := mul_le_mul_of_nonneg_left hlt_c hε'_pos.le
          dsimp [ε'] at hm
          have hcanc : ε / (2 * C_gron) * C_gron = ε / 2 := by field_simp [hC_gron_pos.ne']
          linarith
        exact h1.trans (mul_le_mul_of_nonneg_right h2 hh_pos.le)
      have hfinal_le : ‖h‖⁻¹ * ‖Δ t‖ ≤ ε / 2 := by
        have hm := mul_le_mul_of_nonneg_left (hΔ_gron.trans hgron_eval) (inv_nonneg.mpr hh_pos.le)
        rwa [← mul_assoc, mul_comm ‖h‖⁻¹ (ε / 2), mul_assoc, inv_mul_cancel₀ hh_pos.ne', mul_one] at hm
      exact lt_of_le_of_lt hfinal_le (half_lt_self hε)

  exact ⟨α, Y, hα_ode, hα_joint, hY_cont, h_fderiv, hY_var_ode⟩

end FlowVariational
end
