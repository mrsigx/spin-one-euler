import C1EulerLiouville.Defs
import C1EulerLiouville.AnalyticBridge
import C1EulerLiouville.BridgeLemmas
import C1EulerLiouville.Confinement
import C1EulerLiouville.DriftHead
import C1EulerLiouville.Spectrum
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Topology.Bases

open scoped InnerProductSpace Matrix NNReal ENNReal Classical

noncomputable section

/-! ### Step 1: Cone Expansion, 1-Lipschitz Graph, & Null Trapped Set for `AdaptedSplittingData` -/

private lemma trapped_null_of_data
    {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureTheory.MeasureSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure E)]
    [MeasureTheory.NullSingletonClass (MeasureTheory.volume : MeasureTheory.Measure E)]
    [MeasureTheory.SFinite (MeasureTheory.volume : MeasureTheory.Measure E)]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasureTheory.MeasureSpace F] [BorelSpace F] [SecondCountableTopology F]
    [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure F)]
    [MeasureTheory.SFinite (MeasureTheory.volume : MeasureTheory.Measure F)]
    {f : Vec3 → Vec3} (hf : ContDiff ℝ 1 f) {p : Vec3} (_hfp : f p = p)
    (data : AdaptedSplittingData E F (fderiv ℝ f p)) :
    ∃ U : Set Vec3, IsOpen U ∧ p ∈ U ∧ MeasureTheory.volume (TrappedSet f U) = 0 := by
  let φ_aff : (E × F) → Vec3 := fun w => data.equiv.symm w + p
  let g : (E × F) → (E × F) := fun w => data.equiv (f (φ_aff w) - p)
  let L_lin : (E × F) →L[ℝ] (E × F) := data.DE.prodMap data.DF
  let R_map : (E × F) → (E × F) := fun w => g w - L_lin w
  have hφ_cd : ContDiff ℝ 1 φ_aff :=
    data.equiv.symm.contDiff.add contDiff_const
  have hg_cd : ContDiff ℝ 1 g :=
    data.equiv.contDiff.comp ((hf.comp hφ_cd).sub contDiff_const)
  have hR_cd : ContDiff ℝ 1 R_map := hg_cd.sub L_lin.contDiff
  -- Show fderiv ℝ R_map 0 = 0
  have hR_fd0 : fderiv ℝ R_map 0 = 0 := by
    have hφ_fd : HasFDerivAt φ_aff data.equiv.symm.toContinuousLinearMap 0 := by
      have h1 := data.equiv.symm.toContinuousLinearMap.hasFDerivAt (x := (0 : E × F))
      simpa [φ_aff] using h1.add_const p
    have hφ0 : φ_aff 0 = p := by simp [φ_aff]
    have hf_fd : HasFDerivAt f (fderiv ℝ f p) (φ_aff 0) := by
      rw [hφ0]
      exact (hf.differentiable one_ne_zero p).hasFDerivAt
    have hcomp1 : HasFDerivAt (fun w => f (φ_aff w) - p)
        ((fderiv ℝ f p).comp data.equiv.symm.toContinuousLinearMap) 0 :=
      (hf_fd.comp 0 hφ_fd).sub_const p
    have hg_fd : HasFDerivAt g
        (data.equiv.toContinuousLinearMap.comp
          ((fderiv ℝ f p).comp data.equiv.symm.toContinuousLinearMap)) 0 :=
      (data.equiv.toContinuousLinearMap.hasFDerivAt (x := f (φ_aff 0) - p)).comp 0 hcomp1
    have hconj_clm : data.equiv.toContinuousLinearMap.comp
        ((fderiv ℝ f p).comp data.equiv.symm.toContinuousLinearMap) = L_lin := by
      refine ContinuousLinearMap.ext fun w => ?_
      change data.equiv ((fderiv ℝ f p) (data.equiv.symm w)) = (data.DE w.1, data.DF w.2)
      rw [data.hconj (data.equiv.symm w), data.equiv.apply_symm_apply]
    have hR_fd : HasFDerivAt R_map (L_lin - L_lin) 0 := by
      rw [hconj_clm] at hg_fd
      exact hg_fd.sub (L_lin.hasFDerivAt (x := (0 : E × F)))
    simpa using hR_fd.fderiv
  -- Choose ε = (mu - lam') / 5 > 0 and ball W_r = ball 0 r where ‖fderiv R_map w‖ ≤ ε
  rcases data.hrate with ⟨h1_lam, hlam_mu⟩
  set ε : ℝ := (data.mu - data.lam') / 5
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  have h_cont_fd : Continuous (fun w : E × F => ‖fderiv ℝ R_map w‖) :=
    (hR_cd.continuous_fderiv one_ne_zero).norm
  rcases Metric.continuousAt_iff.mp (h_cont_fd.continuousAt (x := (0 : E × F))) ε hε_pos with
    ⟨r, hr_pos, hr_ball⟩
  set W_r : Set (E × F) := Metric.ball (0 : E × F) r
  have hR_bnd : ∀ w ∈ W_r, ‖fderiv ℝ R_map w‖ ≤ ε := by
    intro w hw
    have hd := hr_ball hw
    rw [hR_fd0, norm_zero, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hd
    exact hd.le
  have hR_lip : ∀ {w₁ w₂ : E × F}, w₁ ∈ W_r → w₂ ∈ W_r → ‖R_map w₂ - R_map w₁‖ ≤ ε * ‖w₂ - w₁‖ := by
    intro w₁ w₂ hw₁ hw₂
    exact (convex_ball (0 : E × F) r).norm_image_sub_le_of_norm_fderiv_le
      (fun w _ => hR_cd.differentiable one_ne_zero w) hR_bnd hw₁ hw₂
  -- Step 1b: One-step Eq. (14) cone preservation & expansion
  have h_cone_step : ∀ {w₁ w₂ : E × F}, w₁ ∈ W_r → w₂ ∈ W_r →
      ‖w₂.2 - w₁.2‖ ≤ ‖w₂.1 - w₁.1‖ →
      (data.mu - 2 * ε) * ‖w₂.1 - w₁.1‖ ≤ ‖(g w₂).1 - (g w₁).1‖ ∧
      ‖(g w₂).2 - (g w₁).2‖ ≤ ‖(g w₂).1 - (g w₁).1‖ := by
    intro w₁ w₂ hw₁ hw₂ hcone
    have hnorm_prod : ‖w₂ - w₁‖ = ‖w₂.1 - w₁.1‖ := by
      rw [Prod.norm_def]
      exact max_eq_left hcone
    have hR_le : ‖R_map w₂ - R_map w₁‖ ≤ ε * ‖w₂.1 - w₁.1‖ := by
      rw [← hnorm_prod]
      exact hR_lip hw₁ hw₂
    have hR1_le : ‖(R_map w₂ - R_map w₁).1‖ ≤ ε * ‖w₂.1 - w₁.1‖ :=
      (le_max_left _ _).trans hR_le
    have hR2_le : ‖(R_map w₂ - R_map w₁).2‖ ≤ ε * ‖w₂.1 - w₁.1‖ :=
      (le_max_right _ _).trans hR_le
    have hg1_eq : (g w₂).1 - (g w₁).1 = data.DE (w₂.1 - w₁.1) + (R_map w₂ - R_map w₁).1 := by
      change (g w₂).1 - (g w₁).1 = data.DE (w₂.1 - w₁.1) + ((g w₂).1 - data.DE w₂.1 - ((g w₁).1 - data.DE w₁.1))
      rw [map_sub]
      abel
    have hg2_eq : (g w₂).2 - (g w₁).2 = data.DF (w₂.2 - w₁.2) + (R_map w₂ - R_map w₁).2 := by
      change (g w₂).2 - (g w₁).2 = data.DF (w₂.2 - w₁.2) + ((g w₂).2 - data.DF w₂.2 - ((g w₁).2 - data.DF w₁.2))
      rw [map_sub]
      abel
    have hE_low : data.mu * ‖w₂.1 - w₁.1‖ - ε * ‖w₂.1 - w₁.1‖ ≤ ‖(g w₂).1 - (g w₁).1‖ := by
      have hsub_eq : data.DE (w₂.1 - w₁.1) = ((g w₂).1 - (g w₁).1) - (R_map w₂ - R_map w₁).1 := by
        rw [hg1_eq]; abel
      have htri : ‖data.DE (w₂.1 - w₁.1)‖ ≤ ‖(g w₂).1 - (g w₁).1‖ + ‖(R_map w₂ - R_map w₁).1‖ := by
        rw [hsub_eq]
        exact norm_sub_le _ _
      have hexp := data.hE_expand (w₂.1 - w₁.1)
      linarith
    have hF_up : ‖(g w₂).2 - (g w₁).2‖ ≤ (data.lam' + ε) * ‖w₂.1 - w₁.1‖ := by
      rw [hg2_eq]
      have htri := norm_add_le (data.DF (w₂.2 - w₁.2)) (R_map w₂ - R_map w₁).2
      have hbnd := data.hF_bound (w₂.2 - w₁.2)
      have hlam_pos : 0 < data.lam' := by linarith
      have hm := mul_le_mul_of_nonneg_left hcone hlam_pos.le
      linarith
    have hgap1 : (data.mu - 2 * ε) * ‖w₂.1 - w₁.1‖ ≤ (data.mu - ε) * ‖w₂.1 - w₁.1‖ := by
      have : 0 ≤ ε * ‖w₂.1 - w₁.1‖ := mul_nonneg hε_pos.le (norm_nonneg _)
      linarith
    have hgap2 : (data.lam' + ε) * ‖w₂.1 - w₁.1‖ ≤ (data.mu - ε) * ‖w₂.1 - w₁.1‖ := by
      have hcoef : data.lam' + ε ≤ data.mu - ε := by dsimp [ε]; linarith
      exact mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)
    refine ⟨?_, ?_⟩
    · linarith
    · linarith
  -- Step 2: 1-Lipschitz graph property on T_coord
  set T_coord : Set (E × F) := ⋂ n : ℕ, (g^[n]) ⁻¹' W_r
  have h_graph : ∀ {w₁ w₂ : E × F}, w₁ ∈ T_coord → w₂ ∈ T_coord →
      ‖w₂.1 - w₁.1‖ ≤ ‖w₂.2 - w₁.2‖ := by
    intro w₁ w₂ hw₁ hw₂
    by_contra! hgt
    rw [Set.mem_iInter] at hw₁ hw₂
    have hΔ_pos : 0 < ‖w₂.1 - w₁.1‖ := lt_of_le_of_lt (norm_nonneg _) hgt
    set ρ : ℝ := data.mu - 2 * ε
    have hρ_gt1 : 1 < ρ := by dsimp [ρ, ε]; linarith
    have hind : ∀ n : ℕ,
        ‖(g^[n] w₂).2 - (g^[n] w₁).2‖ ≤ ‖(g^[n] w₂).1 - (g^[n] w₁).1‖ ∧
        ρ ^ n * ‖w₂.1 - w₁.1‖ ≤ ‖(g^[n] w₂).1 - (g^[n] w₁).1‖ := by
      intro n
      induction n with
      | zero =>
        simp [hgt.le]
      | succ k ih =>
        have hstep := h_cone_step (hw₁ k) (hw₂ k) ih.1
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        refine ⟨hstep.2, ?_⟩
        have hρ_pos : 0 ≤ ρ := by linarith
        have hm := mul_le_mul_of_nonneg_left ih.2 hρ_pos
        have hpow : ρ * (ρ ^ k * ‖w₂.1 - w₁.1‖) = ρ ^ (k + 1) * ‖w₂.1 - w₁.1‖ := by
          rw [pow_succ']; ring
        rw [hpow] at hm
        exact hm.trans hstep.1
    have hbdd_n : ∀ n : ℕ, ‖(g^[n] w₂).1 - (g^[n] w₁).1‖ < 2 * r := by
      intro n
      have h1 : ‖g^[n] w₁‖ < r := by simpa [W_r] using hw₁ n
      have h2 : ‖g^[n] w₂‖ < r := by simpa [W_r] using hw₂ n
      have hc : ‖(g^[n] w₂).1 - (g^[n] w₁).1‖ ≤ ‖g^[n] w₂ - g^[n] w₁‖ := le_max_left _ _
      have htri : ‖g^[n] w₂ - g^[n] w₁‖ ≤ ‖g^[n] w₂‖ + ‖g^[n] w₁‖ := norm_sub_le _ _
      linarith
    have htend : Filter.Tendsto (fun n : ℕ => ρ ^ n * ‖w₂.1 - w₁.1‖) Filter.atTop Filter.atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt hρ_gt1).atTop_mul_const hΔ_pos
    rcases (Filter.tendsto_atTop.mp htend (2 * r)).exists with ⟨n, hn⟩
    linarith [(hind n).2, hbdd_n n]
  -- Step 3: Measurability, subsingleton fibers, Fubini, & Haar transfer to Vec3
  have hT_meas : MeasurableSet T_coord := by
    refine MeasurableSet.iInter fun n => ?_
    exact Metric.isOpen_ball.measurableSet.preimage (hg_cd.continuous.iterate n).measurable
  have hT_fib : ∀ u : F, (MeasureTheory.volume : MeasureTheory.Measure E) {e : E | (e, u) ∈ T_coord} = 0 := by
    intro u
    have hsub : ({e : E | (e, u) ∈ T_coord}).Subsingleton := by
      intro e₁ he₁ e₂ he₂
      have hg_le := h_graph he₁ he₂
      simp only [sub_self, norm_zero] at hg_le
      exact (sub_eq_zero.mp (norm_le_zero_iff.mp hg_le)).symm
    exact hsub.measure_zero _
  have hT_prod_zero : ((MeasureTheory.volume : MeasureTheory.Measure E).prod
      (MeasureTheory.volume : MeasureTheory.Measure F)) T_coord = 0 := by
    rw [MeasureTheory.Measure.prod_apply_symm hT_meas]
    simp [show (fun u : F => (MeasureTheory.volume : MeasureTheory.Measure E) ((fun e : E => (e, u)) ⁻¹' T_coord)) =
      fun _ => 0 from funext hT_fib]
  -- Define U = φ_aff '' W_r on Vec3
  let φ_homeo : (E × F) ≃ₜ Vec3 := data.equiv.symm.toHomeomorph.trans (Homeomorph.addRight p)
  have hφ_eq : ⇑φ_homeo = φ_aff := rfl
  set U : Set Vec3 := φ_aff '' W_r
  have hU_open : IsOpen U :=
    φ_homeo.isOpenMap W_r Metric.isOpen_ball
  have hp_mem : p ∈ U := ⟨0, Metric.mem_ball_self hr_pos, by simp [φ_aff]⟩
  have h_conj_iter : ∀ (n : ℕ) (w : E × F), (f^[n]) (φ_aff w) = φ_aff ((g^[n]) w) := by
    intro n
    induction n with
    | zero =>
      intro w; rfl
    | succ k ih =>
      intro w
      rw [Function.iterate_succ_apply', ih w, Function.iterate_succ_apply']
      dsimp [φ_aff, g]
      rw [data.equiv.symm_apply_apply, sub_add_cancel]
  have h_trap_eq : TrappedSet f U = φ_aff '' T_coord := by
    ext y
    constructor
    · intro hy
      rw [TrappedSet, Set.mem_iInter] at hy
      have hy0 : y ∈ U := by simpa using hy 0
      rcases hy0 with ⟨w, _, rfl⟩
      refine ⟨w, ?_, rfl⟩
      rw [Set.mem_iInter]
      intro n
      have hyn : (f^[n]) (φ_aff w) ∈ U := hy n
      rw [h_conj_iter n w] at hyn
      rcases hyn with ⟨w', hw', heq⟩
      have hww' : w' = g^[n] w := φ_homeo.injective heq
      rw [Set.mem_preimage, ← hww']
      exact hw'
    · rintro ⟨w, hw, rfl⟩
      rw [Set.mem_iInter] at hw
      rw [TrappedSet, Set.mem_iInter]
      intro n
      rw [Set.mem_preimage, h_conj_iter n w]
      exact ⟨g^[n] w, hw n, rfl⟩
  have h_vol_zero : MeasureTheory.volume (TrappedSet f U) = 0 := by
    rw [h_trap_eq]
    exact volume_image_equiv_symm_add_eq_zero data.equiv p hT_prod_zero
  exact ⟨U, hU_open, hp_mem, h_vol_zero⟩

private lemma exists_open_trapped_null {b : ℝ} {V : Vec3 → Vec3} (hV : ContDiff ℝ 1 V)
    (flow : CompleteC1Flow (drift b V)) {p : Vec3} (hp : drift b V p = 0)
    (hspl : AdaptedSplitting (fderiv ℝ (flow.Φ (-1)) p)) :
    ∃ U : Set Vec3, IsOpen U ∧ p ∈ U ∧ MeasureTheory.volume (TrappedSet (flow.Φ (-1)) U) = 0 := by
  have hB : ContDiff ℝ 1 (drift b V) := contDiff_drift b hV
  have hfp : flow.Φ (-1) p = p := flow_eq_self_of_drift_eq_zero hB flow hp (-1)
  have hf_cd : ContDiff ℝ 1 (flow.Φ (-1)) := flow.h_contDiff_space (-1)
  cases hspl with
  | oneTwo data =>
    exact trapped_null_of_data hf_cd hfp data
  | twoOne data =>
    exact trapped_null_of_data hf_cd hfp data

/-! ### Step 2: Countable Subcover & `volume (BadBasin V flow) = 0` -/

private lemma iterate_flow_neg_one {B : Vec3 → Vec3} (flow : CompleteC1Flow B) (n : ℕ) (y : Vec3) :
    ((flow.Φ (-1))^[n]) y = flow.Φ (-(n : ℝ)) y := by
  induction n with
  | zero =>
    simp [flow.h_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, ← flow.h_add]
    congr 1
    push_cast
    ring

private lemma bad_basin_volume_zero {b : ℝ} (hb : 0 < b) {V : Vec3 → Vec3}
    (hV : ContDiff ℝ 1 V) (hsub : Sublinear V)
    (flow : CompleteC1Flow (drift b V))
    (hm2 : M2PendingHypotheses b V flow) :
    MeasureTheory.volume (BadBasin V flow) = 0 := by
  let f : Vec3 → Vec3 := flow.Φ (-1)
  have hex_U : ∀ p : Vec3, p ∈ BadSet b V →
      ∃ U : Set Vec3, IsOpen U ∧ p ∈ U ∧ MeasureTheory.volume (TrappedSet f U) = 0 := by
    intro p hp
    exact exists_open_trapped_null hV flow hp.1 (hm2.adaptedSplitting p hp)
  let U_choice : Vec3 → Set Vec3 := fun p =>
    if hp : p ∈ BadSet b V then Classical.choose (hex_U p hp) else ∅
  have hU_open : ∀ p ∈ BadSet b V, IsOpen (U_choice p) := by
    intro p hp
    dsimp [U_choice]
    rw [dif_pos hp]
    exact (Classical.choose_spec (hex_U p hp)).1
  have hp_in_U : ∀ p ∈ BadSet b V, p ∈ U_choice p := by
    intro p hp
    dsimp [U_choice]
    rw [dif_pos hp]
    exact (Classical.choose_spec (hex_U p hp)).2.1
  have hU_null : ∀ p ∈ BadSet b V, MeasureTheory.volume (TrappedSet f (U_choice p)) = 0 := by
    intro p hp
    dsimp [U_choice]
    rw [dif_pos hp]
    exact (Classical.choose_spec (hex_U p hp)).2.2
  rcases TopologicalSpace.isOpen_biUnion_countable (BadSet b V) U_choice hU_open with
    ⟨I_cnt, hI_sub, hI_count, hI_eq⟩
  rcases backward_confinement_and_omega_limit hb hV hsub flow with ⟨_, _, h_conf_all⟩
  have h_basin_sub : BadBasin V flow ⊆
      ⋃ q ∈ I_cnt, ⋃ N : ℕ, (flow.Φ (N : ℝ)) '' TrappedSet f (U_choice q) := by
    intro x hx
    rcases hx with ⟨p, hpK, hpBad⟩
    have hK_eq : backwardOmegaLimitSet flow x = {p} :=
      hm2.rank2Singleton.singleton_of_bad x p hpBad hpK
    have hp_in_biU : p ∈ ⋃ p' ∈ BadSet b V, U_choice p' :=
      Set.mem_biUnion hpBad (hp_in_U p hpBad)
    rw [← hI_eq] at hp_in_biU
    rcases Set.mem_iUnion₂.mp hp_in_biU with ⟨q, hqI, hp_Uq⟩
    have hUq_open : IsOpen (U_choice q) := hU_open q (hI_sub hqI)
    rcases Metric.isOpen_iff.mp hUq_open p hp_Uq with ⟨δ, hδ_pos, hball_sub⟩
    have hdist_tend := (h_conf_all x).2.2.2.2
    rw [hK_eq, Metric.tendsto_atTop] at hdist_tend
    rcases hdist_tend δ hδ_pos with ⟨T_hit, hT_hit⟩
    set N : ℕ := Nat.ceil (max 0 T_hit)
    have hT_le_N : T_hit ≤ (N : ℝ) := le_trans (le_max_right 0 T_hit) (Nat.le_ceil _)
    set y : Vec3 := flow.Φ (-(N : ℝ)) x
    have hy_trap : y ∈ TrappedSet f (U_choice q) := by
      rw [TrappedSet, Set.mem_iInter]
      intro n
      rw [Set.mem_preimage]
      dsimp [f, y]
      rw [iterate_flow_neg_one flow n, ← flow.h_add]
      have htime : -(n : ℝ) + -(N : ℝ) = -((N + n : ℕ) : ℝ) := by push_cast; ring
      rw [htime]
      have ht_ge : T_hit ≤ ((N + n : ℕ) : ℝ) := by
        have hNN : (N : ℝ) ≤ ((N + n : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right N n
        exact le_trans hT_le_N hNN
      have hd := hT_hit ((N + n : ℕ) : ℝ) ht_ge
      rw [Metric.infDist_singleton, Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hd
      exact hball_sub hd
    have hx_eq : flow.Φ (N : ℝ) y = x := by
      dsimp [y]
      rw [← flow.h_add, add_neg_cancel, flow.h_zero]
    exact Set.mem_iUnion₂.mpr ⟨q, hqI, Set.mem_iUnion.mpr ⟨N, y, hy_trap, hx_eq⟩⟩
  refine MeasureTheory.measure_mono_null h_basin_sub ?_
  rw [MeasureTheory.measure_biUnion_null_iff hI_count]
  intro q hqI
  rw [MeasureTheory.measure_iUnion_null_iff]
  intro N
  exact c1_image_null (flow.h_contDiff_space (N : ℝ)) (hU_null q (hI_sub hqI))

/-! ### Step 3: 2-Leg Forward Cauchy–Weber Decay Outside `BadBasin` & Density Closure -/

private lemma inner_clm_eq_symPart_quad (L : Vec3 →L[ℝ] Vec3) (w : Vec3) :
    ⟪w, L w⟫_ℝ = ⟪w, ofFun3 (symPart (fderivToMat3 L) *ᵥ toFun3 w)⟫_ℝ := by
  rw [inner_eq_dotProduct3, inner_eq_dotProduct3, toFun3_apply_clm, toFun3_ofFun3]
  simp [symPart, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply]
  ring

private lemma curl_eq_zero_of_not_mem_badBasin {a b : ℝ} (hb : 0 < b) (hab : b < a)
    {V : Vec3 → Vec3} {P : Vec3 → ℝ} (hsol : ProfileSolution a b V P) (hsub : Sublinear V)
    (flow : CompleteC1Flow (drift b V)) (hcw : C1CauchyWeber a b V P flow)
    {x : Vec3} (hx_good : x ∉ BadBasin V flow) :
    curl3 V x = 0 := by
  rcases hsol with ⟨hV, hP, hdiv, hmom⟩
  let B : Vec3 → Vec3 := drift b V
  let z : ℝ → Vec3 := backwardOrbit flow x
  let K : Set Vec3 := backwardOmegaLimitSet flow x
  set m : ℝ := 3 * b
  set d : ℝ := a - b
  have hd_pos : 0 < d := by dsimp [d]; linarith
  have hB_cd : ContDiff ℝ 1 B := contDiff_drift b hV
  rcases backward_confinement_and_omega_limit hb hV hsub flow with ⟨R₀, _, h_conf_all⟩
  rcases h_conf_all x with ⟨⟨T_ball, hTb_nn, hT_ball⟩, _, _, _, _⟩
  rcases drift_head_monotone_and_limit_eq hb hab ⟨hV, hP, hdiv, hmom⟩ hsub flow x with
    ⟨_, _, _, _, _, hK_eq0⟩
  -- Every y ∈ K is a non-bad equilibrium: ⟪w, (fderiv B y) w⟫ ≤ m ‖w‖²
  have hK_quad : ∀ y ∈ K, ∀ w : Vec3, ⟪w, (fderiv ℝ B y) w⟫_ℝ ≤ m * ‖w‖ ^ 2 := by
    intro y hyK w
    have hy_not_bad : ¬ IsBadEquilibrium b V y := by
      intro hbad
      exact hx_good ⟨y, hyK, hbad⟩
    have hyB0 : drift b V y = 0 := (hK_eq0 y hyK).1
    by_cases hw : w = 0
    · subst hw; simp
    · by_contra! hgt
      apply hy_not_bad
      refine ⟨hyB0, w, hw, ?_⟩
      unfold jac
      rw [← inner_clm_eq_symPart_quad (fderiv ℝ B y) w]
      exact hgt
  -- Open neighborhood U_K of K where ⟪w, (fderiv B q) w⟫ ≤ (m + d/2) ‖w‖²
  have hex_rad : ∀ y ∈ K, ∃ r > (0 : ℝ), ∀ q ∈ Metric.ball y r,
      ‖fderiv ℝ B q - fderiv ℝ B y‖ ≤ d / 2 := by
    intro y _
    have hcont := (hB_cd.continuous_fderiv one_ne_zero).continuousAt (x := y)
    rcases Metric.continuousAt_iff.mp hcont (d / 2) (half_pos hd_pos) with ⟨r, hr_pos, hr⟩
    refine ⟨r, hr_pos, fun q hq => ?_⟩
    rw [← dist_eq_norm]
    exact (hr hq).le
  let r_choice : Vec3 → ℝ := fun y =>
    if hy : y ∈ K then Classical.choose (hex_rad y hy) else 1
  set U_K : Set Vec3 := ⋃ y ∈ K, Metric.ball y (r_choice y)
  have hUK_open : IsOpen U_K := isOpen_biUnion fun y _ => Metric.isOpen_ball
  have hK_sub_UK : K ⊆ U_K := by
    intro y hyK
    refine Set.mem_biUnion hyK ?_
    dsimp [r_choice]
    rw [dif_pos hyK]
    exact Metric.mem_ball_self (Classical.choose_spec (hex_rad y hyK)).1
  have hUK_quad : ∀ q ∈ U_K, ∀ w : Vec3, ⟪w, (fderiv ℝ B q) w⟫_ℝ ≤ (m + d / 2) * ‖w‖ ^ 2 := by
    intro q hq w
    rcases Set.mem_iUnion₂.mp hq with ⟨y, hyK, hq_ball⟩
    dsimp [r_choice] at hq_ball
    rw [dif_pos hyK] at hq_ball
    have hdiff_le : ‖fderiv ℝ B q - fderiv ℝ B y‖ ≤ d / 2 :=
      (Classical.choose_spec (hex_rad y hyK)).2 q hq_ball
    have hsplit : ⟪w, (fderiv ℝ B q) w⟫_ℝ =
        ⟪w, (fderiv ℝ B y) w⟫_ℝ + ⟪w, ((fderiv ℝ B q - fderiv ℝ B y) w)⟫_ℝ := by
      simp [sub_apply, inner_sub_right]
    have hrem : ⟪w, ((fderiv ℝ B q - fderiv ℝ B y) w)⟫_ℝ ≤ (d / 2) * ‖w‖ ^ 2 := by
      have h1 := (le_abs_self _).trans (abs_real_inner_le_norm w ((fderiv ℝ B q - fderiv ℝ B y) w))
      have h2 := (fderiv ℝ B q - fderiv ℝ B y).le_opNorm w
      have h3 : ‖w‖ * (‖fderiv ℝ B q - fderiv ℝ B y‖ * ‖w‖) ≤ ‖w‖ * ((d / 2) * ‖w‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdiff_le (norm_nonneg w)) (norm_nonneg w)
      have h4 : ‖w‖ * ‖(fderiv ℝ B q - fderiv ℝ B y) w‖ ≤ ‖w‖ * (‖fderiv ℝ B q - fderiv ℝ B y‖ * ‖w‖) :=
        mul_le_mul_of_nonneg_left h2 (norm_nonneg w)
      linarith [show ‖w‖ * ((d / 2) * ‖w‖) = (d / 2) * ‖w‖ ^ 2 by ring]
    linarith [hK_quad y hyK w]
  -- Cantor compactness enters U_K for t ≥ T₀
  set C : ℕ → Set Vec3 := fun n => closure (z '' Set.Ici (n : ℝ))
  set N_b : ℕ := Nat.ceil T_ball
  have hCNb_sub : C N_b ⊆ Metric.closedBall 0 R₀ := by
    refine closure_minimal ?_ Metric.isClosed_closedBall
    rintro _ ⟨t, ht : (N_b : ℝ) ≤ t, rfl⟩
    exact hT_ball t (le_trans (Nat.le_ceil T_ball) ht)
  have hCNb_comp : IsCompact (C N_b) :=
    (isCompact_closedBall (0 : Vec3) R₀).of_isClosed_subset isClosed_closure hCNb_sub
  have hC_anti : ∀ {n₁ n₂ : ℕ}, n₁ ≤ n₂ → C n₂ ⊆ C n₁ := fun h12 =>
    closure_mono (Set.image_mono (Set.Ici_subset_Ici.mpr (Nat.cast_le.mpr h12)))
  have hex_Nu : ∃ k : ℕ, C (N_b + k) ⊆ U_K := by
    by_contra! hall
    set F_seq : ℕ → Set Vec3 := fun k => C (N_b + k) ∩ U_Kᶜ
    have hF_ne : ∀ k : ℕ, (F_seq k).Nonempty := by
      intro k
      rcases Set.not_subset.mp (hall k) with ⟨q, hqC, hqU⟩
      exact ⟨q, hqC, hqU⟩
    have hD0_comp : IsCompact (C (N_b + 0) ∩ U_Kᶜ) := by
      simpa using hCNb_comp.inter_right hUK_open.isClosed_compl
    have h_inter := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed F_seq
      (fun k => Set.inter_subset_inter_left _ (hC_anti (Nat.add_le_add_left (Nat.le_succ k) N_b)))
      hF_ne
      hD0_comp
      (fun _ => isClosed_closure.inter hUK_open.isClosed_compl)
    rcases h_inter with ⟨q, hq⟩
    rw [Set.mem_iInter] at hq
    have hqK : q ∈ K := by
      show q ∈ ⋂ n : ℕ, C n
      rw [Set.mem_iInter]
      intro n
      rcases le_or_gt N_b n with hle | hlt
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
        exact (hq k).1
      · exact hC_anti hlt.le (by simpa using (hq 0).1)
    exact (hq 0).2 (hK_sub_UK hqK)
  rcases hex_Nu with ⟨k_u, hk_u⟩
  set T₀ : ℝ := max T_ball ((N_b + k_u : ℕ) : ℝ)
  have hz_in_UK : ∀ t : ℝ, T₀ ≤ t → z t ∈ U_K ∧ z t ∈ Metric.closedBall 0 R₀ := by
    intro t ht
    have ht1 : T_ball ≤ t := le_trans (le_max_left _ _) ht
    have ht2 : ((N_b + k_u : ℕ) : ℝ) ≤ t := le_trans (le_max_right _ _) ht
    exact ⟨hk_u (subset_closure ⟨t, ht2, rfl⟩), hT_ball t ht1⟩
  -- Compactness bounds on closedBall 0 R₀ for curl3 V and fderiv (flow.Φ T₀)
  have h_cont_curl : Continuous (curl3 V) := by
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
  have hcomp_Ω : IsCompact ((fun y : Vec3 => ‖curl3 V y‖) '' Metric.closedBall (0 : Vec3) R₀) :=
    (isCompact_closedBall (0 : Vec3) R₀).image h_cont_curl.norm
  have hcomp_DT0 : IsCompact ((fun y : Vec3 => ‖fderiv ℝ (flow.Φ T₀) y‖) '' Metric.closedBall (0 : Vec3) R₀) :=
    (isCompact_closedBall (0 : Vec3) R₀).image ((flow.h_contDiff_space T₀).continuous_fderiv one_ne_zero).norm
  rcases hcomp_Ω.bddAbove with ⟨M_Ω, hM_Ω⟩
  rcases hcomp_DT0.bddAbove with ⟨M_T0, hM_T0⟩
  set C_x : ℝ := (|M_T0| + 1) * (|M_Ω| + 1) * Real.exp (-(m + d / 2) * T₀)
  -- Prove ‖curl3 V x‖ ≤ C_x * exp(-(d/2)*T) for all T ≥ T₀
  have h_exp_decay : ∀ T : ℝ, T₀ ≤ T → ‖curl3 V x‖ ≤ C_x * Real.exp (-(d / 2) * T) := by
    intro T hT
    set ω_T : Vec3 := curl3 V (z T)
    let v : ℝ → Vec3 := fun s => (fderiv ℝ (flow.Φ s) (z T)) ω_T
    let ψ : ℝ → ℝ := fun s => Real.exp (-2 * (m + d / 2) * s) * ‖v s‖ ^ 2
    have hv_deriv : ∀ s : ℝ, HasDerivAt v ((fderiv ℝ B (flow.Φ s (z T))) (v s)) s := by
      intro s
      exact (ContinuousLinearMap.apply ℝ Vec3 ω_T).hasFDerivAt.comp_hasDerivAt s
        (flow.h_var_ode s (z T))
    have hψ_deriv : ∀ s : ℝ, HasDerivAt ψ
        (Real.exp (-2 * (m + d / 2) * s) *
          (2 * ⟪v s, (fderiv ℝ B (flow.Φ s (z T))) (v s)⟫_ℝ - 2 * (m + d / 2) * ‖v s‖ ^ 2)) s := by
      intro s
      have hexp : HasDerivAt (fun u => Real.exp (-2 * (m + d / 2) * u))
          (Real.exp (-2 * (m + d / 2) * s) * (-2 * (m + d / 2) * 1)) s :=
        ((hasDerivAt_id s).const_mul (-2 * (m + d / 2))).exp
      have hnsq := hasDerivAt_norm_sq_comp (hv_deriv s)
      refine (hexp.mul hnsq).congr_deriv ?_
      ring
    have hψ_le0 : ψ (T - T₀) ≤ ψ 0 := by
      rcases eq_or_lt_of_le hT with rfl | hlt
      · rw [sub_self]
      · have hpos : 0 < T - T₀ := sub_pos.mpr hlt
        have hψ_cont : Continuous ψ := by
          have hexp_c : Continuous (fun s : ℝ => Real.exp (-2 * (m + d / 2) * s)) :=
            Real.continuous_exp.comp (continuous_const.mul continuous_id)
          have hv_cont : Continuous v := by
            have hf_cont : Continuous (fun s : ℝ => fderiv ℝ (flow.Φ s) (z T)) :=
              flow.h_cont_fderiv_joint.comp (continuous_id.prodMk continuous_const)
            exact (ContinuousLinearMap.apply ℝ Vec3 ω_T).continuous.comp hf_cont
          exact hexp_c.mul (hv_cont.norm.pow 2)
        rcases exists_hasDerivAt_eq_slope ψ _ hpos hψ_cont.continuousOn
          (fun s _ => hψ_deriv s) with ⟨c, hc_mem, hc_eq⟩
        have h_orb_c : flow.Φ c (z T) = z (T - c) := by
          dsimp [z, backwardOrbit]
          rw [← flow.h_add]
          congr 1; ring
        have hc_ge : T₀ ≤ T - c := by linarith [hc_mem.2]
        have hc_UK : flow.Φ c (z T) ∈ U_K := by
          rw [h_orb_c]; exact (hz_in_UK (T - c) hc_ge).1
        have hq_c := hUK_quad (flow.Φ c (z T)) hc_UK (v c)
        have hderiv_nonpos : Real.exp (-2 * (m + d / 2) * c) *
            (2 * ⟪v c, (fderiv ℝ B (flow.Φ c (z T))) (v c)⟫_ℝ - 2 * (m + d / 2) * ‖v c‖ ^ 2) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
        have hdiv_nonpos : (ψ (T - T₀) - ψ 0) / ((T - T₀) - 0) ≤ 0 := hc_eq ▸ hderiv_nonpos
        rw [sub_zero, div_nonpos_iff] at hdiv_nonpos
        rcases hdiv_nonpos with ⟨_, hbad_pos⟩ | ⟨hh, _⟩
        · linarith
        · linarith
    have hv0 : v 0 = ω_T := by
      dsimp [v]
      have hid : flow.Φ 0 = id := funext flow.h_zero
      rw [hid, fderiv_id]
      rfl
    have hv_leg1 : ‖v (T - T₀)‖ ≤ Real.exp ((m + d / 2) * (T - T₀)) * ‖ω_T‖ := by
      have h1 : Real.exp (-2 * (m + d / 2) * (T - T₀)) * ‖v (T - T₀)‖ ^ 2 ≤ ‖ω_T‖ ^ 2 := by
        simpa [ψ, hv0] using hψ_le0
      have hm := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (2 * (m + d / 2) * (T - T₀))).le
      have hcancel : Real.exp (2 * (m + d / 2) * (T - T₀)) *
          (Real.exp (-2 * (m + d / 2) * (T - T₀)) * ‖v (T - T₀)‖ ^ 2) = ‖v (T - T₀)‖ ^ 2 := by
        rw [← mul_assoc, ← Real.exp_add]
        have : 2 * (m + d / 2) * (T - T₀) + -2 * (m + d / 2) * (T - T₀) = 0 := by ring
        rw [this, Real.exp_zero, one_mul]
      rw [hcancel] at hm
      have hsq_exp : Real.exp (2 * (m + d / 2) * (T - T₀)) * ‖ω_T‖ ^ 2 =
          (Real.exp ((m + d / 2) * (T - T₀)) * ‖ω_T‖) ^ 2 := by
        rw [mul_pow, ← Real.exp_nat_mul]
        congr 2; push_cast; ring
      rw [hsq_exp] at hm
      have h_rhs_nn : 0 ≤ Real.exp ((m + d / 2) * (T - T₀)) * ‖ω_T‖ :=
        mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
      exact (abs_le_of_sq_le_sq' hm h_rhs_nn).2
    -- Leg 2: flow.Φ T = (flow.Φ T₀) ∘ (flow.Φ (T - T₀))
    have h_comp_flow : flow.Φ T = (flow.Φ T₀) ∘ (flow.Φ (T - T₀)) := by
      ext y; simp [← flow.h_add]
    have hzT0_eq : flow.Φ (T - T₀) (z T) = z T₀ := by
      dsimp [z, backwardOrbit]
      rw [← flow.h_add]
      congr 1; ring
    have h_chain : fderiv ℝ (flow.Φ T) (z T) =
        (fderiv ℝ (flow.Φ T₀) (z T₀)).comp (fderiv ℝ (flow.Φ (T - T₀)) (z T)) := by
      rw [h_comp_flow, ← hzT0_eq]
      exact fderiv_comp (z T)
        ((flow.h_contDiff_space T₀).differentiable one_ne_zero _)
        ((flow.h_contDiff_space (T - T₀)).differentiable one_ne_zero _)
    have hx_from_zT : flow.Φ T (z T) = x := by
      dsimp [z, backwardOrbit]
      rw [← flow.h_add, add_neg_cancel, flow.h_zero]
    have hcw_T := hcw.eq9 (z T) T
    rw [hx_from_zT, h_chain, ContinuousLinearMap.comp_apply] at hcw_T
    change curl3 V x = Real.exp (-(a + 2 * b) * T) • (fderiv ℝ (flow.Φ T₀) (z T₀)) (v (T - T₀)) at hcw_T
    have hnorm_x : ‖curl3 V x‖ ≤ Real.exp (-(a + 2 * b) * T) *
        (‖fderiv ℝ (flow.Φ T₀) (z T₀)‖ * ‖v (T - T₀)‖) := by
      rw [hcw_T, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left ((fderiv ℝ (flow.Φ T₀) (z T₀)).le_opNorm _) (Real.exp_pos _).le
    have hzT_ball : z T ∈ Metric.closedBall 0 R₀ := (hz_in_UK T hT).2
    have hzT0_ball : z T₀ ∈ Metric.closedBall 0 R₀ := (hz_in_UK T₀ le_rfl).2
    have hDT0_le : ‖fderiv ℝ (flow.Φ T₀) (z T₀)‖ ≤ |M_T0| + 1 := by
      have hm := hM_T0 ⟨z T₀, hzT0_ball, rfl⟩
      linarith [le_abs_self M_T0]
    have hΩ_le : ‖ω_T‖ ≤ |M_Ω| + 1 := by
      have hm := hM_Ω ⟨z T, hzT_ball, rfl⟩
      dsimp [ω_T]; linarith [le_abs_self M_Ω]
    have hprod1 : ‖v (T - T₀)‖ ≤ Real.exp ((m + d / 2) * (T - T₀)) * (|M_Ω| + 1) :=
      hv_leg1.trans (mul_le_mul_of_nonneg_left hΩ_le (Real.exp_pos _).le)
    have hprod2 : ‖fderiv ℝ (flow.Φ T₀) (z T₀)‖ * ‖v (T - T₀)‖ ≤
        (|M_T0| + 1) * (Real.exp ((m + d / 2) * (T - T₀)) * (|M_Ω| + 1)) :=
      mul_le_mul hDT0_le hprod1 (norm_nonneg _) (by positivity)
    calc
      ‖curl3 V x‖ ≤ Real.exp (-(a + 2 * b) * T) *
          ((|M_T0| + 1) * (Real.exp ((m + d / 2) * (T - T₀)) * (|M_Ω| + 1))) :=
        hnorm_x.trans (mul_le_mul_of_nonneg_left hprod2 (Real.exp_pos _).le)
      _ = (|M_T0| + 1) * (|M_Ω| + 1) *
          (Real.exp (-(a + 2 * b) * T) * Real.exp ((m + d / 2) * (T - T₀))) := by ring
      _ = C_x * Real.exp (-(d / 2) * T) := by
        dsimp [C_x]
        rw [mul_assoc ((|M_T0| + 1) * (|M_Ω| + 1)), ← Real.exp_add, ← Real.exp_add]
        congr 2
        dsimp [m, d]
        ring
  -- Let T → ∞ to force ‖curl3 V x‖ = 0
  have hnorm_zero : ‖curl3 V x‖ = 0 := by
    apply le_antisymm _ (norm_nonneg _)
    by_contra! hpos
    have hCx_pos : 0 < C_x := by dsimp [C_x]; positivity
    set T_big : ℝ := max T₀ ((Real.log ((2 * C_x) / ‖curl3 V x‖)) / (d / 2))
    have hT_ge : T₀ ≤ T_big := le_max_left _ _
    have hlog_le : Real.log ((2 * C_x) / ‖curl3 V x‖) ≤ (d / 2) * T_big := by
      have hd2_pos : 0 < d / 2 := half_pos hd_pos
      have hm := mul_le_mul_of_nonneg_left
        (le_max_right T₀ ((Real.log ((2 * C_x) / ‖curl3 V x‖)) / (d / 2))) hd2_pos.le
      rwa [mul_div_cancel₀ _ hd2_pos.ne'] at hm
    have hexp_ge : (2 * C_x) / ‖curl3 V x‖ ≤ Real.exp ((d / 2) * T_big) := by
      rw [← Real.exp_log (div_pos (by positivity) hpos)]
      exact Real.exp_le_exp.mpr hlog_le
    have hexp_neg_le : Real.exp (-(d / 2) * T_big) ≤ ‖curl3 V x‖ / (2 * C_x) := by
      have h1 : (2 * C_x) ≤ ‖curl3 V x‖ * Real.exp ((d / 2) * T_big) := by
        have := (div_le_iff₀ hpos).mp hexp_ge
        linarith
      rw [le_div_iff₀ (by positivity)]
      have hprod_one : Real.exp (-(d / 2) * T_big) * Real.exp ((d / 2) * T_big) = 1 := by
        rw [← Real.exp_add]
        have : -(d / 2) * T_big + (d / 2) * T_big = 0 := by ring
        rw [this, Real.exp_zero]
      have hm := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(d / 2) * T_big)).le
      have hrhs : Real.exp (-(d / 2) * T_big) * (‖curl3 V x‖ * Real.exp ((d / 2) * T_big)) =
          ‖curl3 V x‖ := by
        calc
          Real.exp (-(d / 2) * T_big) * (‖curl3 V x‖ * Real.exp ((d / 2) * T_big))
              = ‖curl3 V x‖ * (Real.exp (-(d / 2) * T_big) * Real.exp ((d / 2) * T_big)) := by ring
          _ = ‖curl3 V x‖ := by rw [hprod_one, mul_one]
      linarith
    have hbnd := h_exp_decay T_big hT_ge
    have hprod_le : C_x * Real.exp (-(d / 2) * T_big) ≤ ‖curl3 V x‖ / 2 := by
      have hm := mul_le_mul_of_nonneg_left hexp_neg_le hCx_pos.le
      have hc : C_x * (‖curl3 V x‖ / (2 * C_x)) = ‖curl3 V x‖ / 2 := by
        field_simp [hCx_pos.ne']
      linarith
    linarith
  exact norm_eq_zero.mp hnorm_zero

/-! ### Frozen Export 31: Lemma 8 (`bad_basin_measure_zero_and_curl_zero`) -/

theorem bad_basin_measure_zero_and_curl_zero {a b : ℝ} (hb : 0 < b) (hab : b < a)
    {V : Vec3 → Vec3} {P : Vec3 → ℝ} (hsol : ProfileSolution a b V P) (hsub : Sublinear V)
    (flow : CompleteC1Flow (drift b V)) (hcw : C1CauchyWeber a b V P flow)
    (hm2 : M2PendingHypotheses b V flow) :
    MeasureTheory.volume (BadBasin V flow) = 0 ∧ ∀ x : Vec3, curl3 V x = 0 := by
  have hvol : MeasureTheory.volume (BadBasin V flow) = 0 :=
    bad_basin_volume_zero hb hsol.1 hsub flow hm2
  refine ⟨hvol, fun x => ?_⟩
  by_contra hx_ne
  have hV : ContDiff ℝ 1 V := hsol.1
  have h_cont_curl : Continuous (curl3 V) := by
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
  have hpos : 0 < ‖curl3 V x‖ := norm_pos_iff.mpr hx_ne
  rcases Metric.continuousAt_iff.mp (h_cont_curl.norm.continuousAt (x := x))
    (‖curl3 V x‖ / 2) (half_pos hpos) with ⟨r, hr_pos, hr_ball⟩
  have hball_sub : Metric.ball x r ⊆ BadBasin V flow := by
    intro y hy
    by_contra hy_not
    have hy0 := curl_eq_zero_of_not_mem_badBasin hb hab hsol hsub flow hcw hy_not
    have hd := hr_ball hy
    rw [hy0, norm_zero, Real.dist_eq, zero_sub, abs_neg, abs_of_pos hpos] at hd
    linarith
  have hball_zero : MeasureTheory.volume (Metric.ball x r) = 0 :=
    MeasureTheory.measure_mono_null hball_sub hvol
  have hball_pos : 0 < MeasureTheory.volume (Metric.ball x r) :=
    Metric.isOpen_ball.measure_pos MeasureTheory.volume (Metric.nonempty_ball.mpr hr_pos)
  exact hball_pos.ne' hball_zero

end
