import C1EulerLiouville.Defs
import C1EulerLiouville.AnalyticBridge
import C1EulerLiouville.BridgeLemmas
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Separation.Regular

open scoped InnerProductSpace Matrix NNReal ENNReal

noncomputable section

/-! ### Reusable Backward-Orbit Derivative & Continuity Helpers -/

theorem continuous_backwardOrbit {B : Vec3 → Vec3} (flow : CompleteC1Flow B) (x : Vec3) :
    Continuous (backwardOrbit flow x) := by
  unfold backwardOrbit
  exact flow.h_cont_joint.comp (continuous_neg.prodMk continuous_const)

theorem hasDerivAt_backwardOrbit {B : Vec3 → Vec3} (flow : CompleteC1Flow B) (x : Vec3) (t : ℝ) :
    HasDerivAt (backwardOrbit flow x) (-B (backwardOrbit flow x t)) t := by
  unfold backwardOrbit
  have hc := (flow.h_ode (-t) x).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_neg t)
  exact hc.congr_deriv (by simp)

theorem hasDerivAt_norm_sq_comp {z : ℝ → Vec3} {z' : Vec3} {t : ℝ}
    (hz : HasDerivAt z z' t) :
    HasDerivAt (fun s : ℝ => ‖z s‖ ^ 2) (2 * ⟪z t, z'⟫_ℝ) t := by
  have heq : (fun s : ℝ => ‖z s‖ ^ 2) = (fun s : ℝ => ⟪z s, z s⟫_ℝ) := by
    ext s
    rw [real_inner_self_eq_norm_sq]
  rw [heq]
  have hi := hz.inner ℝ hz
  refine hi.congr_deriv ?_
  rw [real_inner_comm z' (z t)]
  ring

/-! ### Frozen Export 25: Lemma 5 (`backward_confinement_and_omega_limit`) -/

theorem backward_confinement_and_omega_limit {b : ℝ} (hb : 0 < b) {V : Vec3 → Vec3}
    (hV : ContDiff ℝ 1 V) (hsub : Sublinear V) (flow : CompleteC1Flow (drift b V)) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ x : Vec3,
      (∃ T : ℝ, 0 ≤ T ∧ ∀ t : ℝ, T ≤ t → backwardOrbit flow x t ∈ Metric.closedBall 0 R₀) ∧
      (backwardOmegaLimitSet flow x).Nonempty ∧
      IsCompact (backwardOmegaLimitSet flow x) ∧
      IsConnected (backwardOmegaLimitSet flow x) ∧
      Filter.Tendsto (fun t => Metric.infDist (backwardOrbit flow x t) (backwardOmegaLimitSet flow x))
        Filter.atTop (nhds 0) := by
  let _ := hV
  rcases (sublinear_iff_forall_eps.mp hsub) (b / 2) (half_pos hb) with ⟨R₀, hR₀_pos, hR₀_bound⟩
  refine ⟨R₀, hR₀_pos, fun x => ?_⟩
  set z : ℝ → Vec3 := backwardOrbit flow x
  set E : ℝ → ℝ := fun s => ‖z s‖ ^ 2
  have hz_cont : Continuous z := continuous_backwardOrbit flow x
  have hE_cont : Continuous E := hz_cont.norm.pow 2
  have hE_deriv : ∀ s : ℝ, HasDerivAt E (-2 * ⟪z s, drift b V (z s)⟫_ℝ) s := by
    intro s
    have hd := hasDerivAt_norm_sq_comp (hasDerivAt_backwardOrbit flow x s)
    refine hd.congr_deriv ?_
    rw [inner_neg_right]
    ring
  have h_coercive : ∀ y : Vec3, R₀ ≤ ‖y‖ → (b / 2) * R₀ ^ 2 ≤ ⟪y, drift b V y⟫_ℝ := by
    intro y hy
    have hVy : ‖V y‖ ≤ (b / 2) * ‖y‖ := hR₀_bound y hy
    have hcs : -⟪y, V y⟫_ℝ ≤ ‖y‖ * ‖V y‖ :=
      (neg_le_abs _).trans (abs_real_inner_le_norm y (V y))
    have hprod : ‖y‖ * ‖V y‖ ≤ (b / 2) * ‖y‖ ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hVy (norm_nonneg y)
      linarith [show ‖y‖ * (b / 2 * ‖y‖) = b / 2 * ‖y‖ ^ 2 by ring]
    have hdr : ⟪y, drift b V y⟫_ℝ = b * ‖y‖ ^ 2 + ⟪y, V y⟫_ℝ := by
      unfold drift
      rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hsq_ge : R₀ ^ 2 ≤ ‖y‖ ^ 2 := sq_le_sq' (by linarith) hy
    nlinarith
  have hE_decay : ∀ s : ℝ, R₀ ^ 2 ≤ E s → -2 * ⟪z s, drift b V (z s)⟫_ℝ ≤ -b * R₀ ^ 2 := by
    intro s hs
    have hnorm : R₀ ≤ ‖z s‖ := by
      have hsq : R₀ ^ 2 ≤ ‖z s‖ ^ 2 := hs
      nlinarith [norm_nonneg (z s)]
    have hc := h_coercive (z s) hnorm
    linarith
  have h_inv : ∀ {t₀ t₁ : ℝ}, t₀ ≤ t₁ → E t₀ ≤ R₀ ^ 2 → E t₁ ≤ R₀ ^ 2 := by
    intro t₀ t₁ ht₀₁ h0
    by_contra! hgt
    set S_in : Set ℝ := {s ∈ Set.Icc t₀ t₁ | E s ≤ R₀ ^ 2}
    have hS_ne : S_in.Nonempty := ⟨t₀, ⟨le_rfl, ht₀₁⟩, h0⟩
    have hS_bdd : BddAbove S_in := ⟨t₁, fun s hs => hs.1.2⟩
    have hS_cl : IsClosed S_in :=
      isClosed_Icc.inter (isClosed_le hE_cont continuous_const)
    set s_star : ℝ := sSup S_in
    have hs_mem : s_star ∈ S_in := hS_cl.csSup_mem hS_ne hS_bdd
    have hs_lt : s_star < t₁ := by
      rcases lt_or_eq_of_le hs_mem.1.2 with hlt | heq
      · exact hlt
      · exfalso
        have : E t₁ ≤ R₀ ^ 2 := heq ▸ hs_mem.2
        linarith
    have h_outside : ∀ s ∈ Set.Ioo s_star t₁, R₀ ^ 2 < E s := by
      intro s hs
      by_contra! hle
      have hs_in : s ∈ S_in := ⟨⟨le_trans hs_mem.1.1 hs.1.le, hs.2.le⟩, hle⟩
      have hs_le : s ≤ s_star := le_csSup hS_bdd hs_in
      linarith [hs.1]
    rcases exists_hasDerivAt_eq_slope E (fun s => -2 * ⟪z s, drift b V (z s)⟫_ℝ) hs_lt
      hE_cont.continuousOn (fun s _ => hE_deriv s) with ⟨c, hc_mem, hc_eq⟩
    have hc_dec : -2 * ⟪z c, drift b V (z c)⟫_ℝ ≤ -b * R₀ ^ 2 :=
      hE_decay c (h_outside c hc_mem).le
    have h_slope_pos : 0 < (E t₁ - E s_star) / (t₁ - s_star) :=
      div_pos (by linarith [hs_mem.2]) (by linarith [hs_lt])
    have hbR_pos : 0 < b * R₀ ^ 2 := by positivity
    linarith
  set T_entry : ℝ := max 0 ((E 0 - R₀ ^ 2) / (b * R₀ ^ 2)) + 1
  have hT_nn : 0 ≤ T_entry := by positivity
  have h_exists_hit : ∃ t₀ ∈ Set.Icc 0 T_entry, E t₀ ≤ R₀ ^ 2 := by
    by_contra! hall
    have hT_pos : 0 < T_entry := by positivity
    rcases exists_hasDerivAt_eq_slope E (fun s => -2 * ⟪z s, drift b V (z s)⟫_ℝ) hT_pos
      hE_cont.continuousOn (fun s _ => hE_deriv s) with ⟨c, hc_mem, hc_eq⟩
    have hc_in : c ∈ Set.Icc 0 T_entry := Set.Ioo_subset_Icc_self hc_mem
    have hc_dec : -2 * ⟪z c, drift b V (z c)⟫_ℝ ≤ -b * R₀ ^ 2 :=
      hE_decay c (hall c hc_in).le
    have hdiff : E T_entry - E 0 ≤ -b * R₀ ^ 2 * T_entry := by
      rw [sub_zero] at hc_eq
      have hdiv : (E T_entry - E 0) / T_entry ≤ -b * R₀ ^ 2 := by linarith
      have hm := (div_le_iff₀ hT_pos).mp hdiv
      linarith
    have hbR_pos : 0 < b * R₀ ^ 2 := by positivity
    have hT_ge : (E 0 - R₀ ^ 2) / (b * R₀ ^ 2) + 1 ≤ T_entry := by
      dsimp [T_entry]
      linarith [le_max_right (0 : ℝ) ((E 0 - R₀ ^ 2) / (b * R₀ ^ 2))]
    have hmul_ge : (E 0 - R₀ ^ 2) + b * R₀ ^ 2 ≤ b * R₀ ^ 2 * T_entry := by
      have hm := mul_le_mul_of_nonneg_left hT_ge hbR_pos.le
      have hdiv_cancel : b * R₀ ^ 2 * ((E 0 - R₀ ^ 2) / (b * R₀ ^ 2)) = E 0 - R₀ ^ 2 :=
        mul_div_cancel₀ _ hbR_pos.ne'
      linarith
    have hET_gt : R₀ ^ 2 < E T_entry := hall T_entry ⟨hT_nn, le_rfl⟩
    linarith
  have h_conf : ∀ t : ℝ, T_entry ≤ t → z t ∈ Metric.closedBall 0 R₀ := by
    intro t ht
    rcases h_exists_hit with ⟨t₀, ht₀_mem, ht₀_le⟩
    have hEt : E t ≤ R₀ ^ 2 := h_inv (le_trans ht₀_mem.2 ht) ht₀_le
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖z t‖ ^ 2 ≤ R₀ ^ 2 := hEt
    nlinarith [norm_nonneg (z t)]
  -- Omega-limit set properties via nested compact connected closures
  set C : ℕ → Set Vec3 := fun n => closure (z '' Set.Ici (n : ℝ))
  set K : Set Vec3 := backwardOmegaLimitSet flow x
  have hK_def : K = ⋂ n : ℕ, C n := rfl
  have hC_anti : ∀ {m n : ℕ}, m ≤ n → C n ⊆ C m := by
    intro m n hmn
    exact closure_mono (Set.image_mono (Set.Ici_subset_Ici.mpr (Nat.cast_le.mpr hmn)))
  have hC_closed : ∀ n : ℕ, IsClosed (C n) := fun _ => isClosed_closure
  have hC_ne : ∀ n : ℕ, (C n).Nonempty :=
    fun n => ⟨z n, subset_closure ⟨(n : ℝ), le_refl (n : ℝ), rfl⟩⟩
  have hC_conn : ∀ n : ℕ, IsConnected (C n) := by
    intro n
    exact ((isConnected_Ici (a := (n : ℝ))).image z hz_cont.continuousOn).closure
  set N₀ : ℕ := Nat.ceil T_entry
  have hT_le_N0 : T_entry ≤ (N₀ : ℝ) := Nat.le_ceil T_entry
  have hCN0_sub : C N₀ ⊆ Metric.closedBall 0 R₀ := by
    refine closure_minimal ?_ Metric.isClosed_closedBall
    rintro _ ⟨t, ht : (N₀ : ℝ) ≤ t, rfl⟩
    exact h_conf t (le_trans hT_le_N0 ht)
  have hCN0_comp : IsCompact (C N₀) :=
    (isCompact_closedBall (0 : Vec3) R₀).of_isClosed_subset (hC_closed N₀) hCN0_sub
  set D : ℕ → Set Vec3 := fun k => C (N₀ + k)
  have hK_eq_D : K = ⋂ k : ℕ, D k := by
    ext y
    simp only [hK_def, Set.mem_iInter, D]
    constructor
    · intro hy k
      exact hy (N₀ + k)
    · intro hy n
      rcases le_or_gt N₀ n with hle | hlt
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
        exact hy k
      · exact hC_anti hlt.le (hy 0)
  have hK_closed : IsClosed K := isClosed_iInter hC_closed
  have hK_comp : IsCompact K := by
    have hK_sub : K ⊆ C N₀ := by
      intro y hy
      rw [hK_def, Set.mem_iInter] at hy
      exact hy N₀
    exact hCN0_comp.of_isClosed_subset hK_closed hK_sub
  have hK_ne : K.Nonempty := by
    rw [hK_eq_D]
    refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed D
      (fun k => hC_anti (Nat.add_le_add_left (Nat.le_succ k) N₀))
      (fun k => hC_ne (N₀ + k))
      (by simpa [D] using hCN0_comp)
      (fun k => hC_closed (N₀ + k))
  have h_open_tail : ∀ {W : Set Vec3}, IsOpen W → K ⊆ W → ∃ n : ℕ, C n ⊆ W := by
    intro W hW_open hKW
    by_contra! hall
    set F : ℕ → Set Vec3 := fun k => D k ∩ Wᶜ
    have hF_ne : ∀ k : ℕ, (F k).Nonempty := by
      intro k
      rcases Set.not_subset.mp (hall (N₀ + k)) with ⟨y, hyD, hyW⟩
      exact ⟨y, hyD, hyW⟩
    have hD0_comp : IsCompact (D 0) := by simpa [D] using hCN0_comp
    have hF_inter_ne : (⋂ k : ℕ, F k).Nonempty :=
      IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed F
        (fun k => Set.inter_subset_inter_left _ (hC_anti (Nat.add_le_add_left (Nat.le_succ k) N₀)))
        hF_ne
        (hD0_comp.inter_right hW_open.isClosed_compl)
        (fun k => (hC_closed (N₀ + k)).inter hW_open.isClosed_compl)
    rcases hF_inter_ne with ⟨y, hyF⟩
    rw [Set.mem_iInter] at hyF
    have hyK : y ∈ K := by
      rw [hK_eq_D, Set.mem_iInter]
      exact fun k => (hyF k).1
    exact (hyF 0).2 (hKW hyK)
  have hK_preconn : IsPreconnected K := by
    intro U V hU hV hK_cov hKU hKV
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty] at h_empty
    set A : Set Vec3 := K \ V
    set B : Set Vec3 := K \ U
    have hA_eq : A = K ∩ U := by
      ext y
      simp only [A, Set.mem_sdiff, Set.mem_inter_iff]
      constructor
      · rintro ⟨hyK, hyV⟩
        rcases hK_cov hyK with hyU | hyV'
        · exact ⟨hyK, hyU⟩
        · exact False.elim (hyV hyV')
      · rintro ⟨hyK, hyU⟩
        refine ⟨hyK, fun hyV => ?_⟩
        have : y ∈ K ∩ (U ∩ V) := ⟨hyK, hyU, hyV⟩
        rw [h_empty] at this
        exact this
    have hB_eq : B = K ∩ V := by
      ext y
      simp only [B, Set.mem_sdiff, Set.mem_inter_iff]
      constructor
      · rintro ⟨hyK, hyU⟩
        rcases hK_cov hyK with hyU' | hyV
        · exact False.elim (hyU hyU')
        · exact ⟨hyK, hyV⟩
      · rintro ⟨hyK, hyV⟩
        refine ⟨hyK, fun hyU => ?_⟩
        have : y ∈ K ∩ (U ∩ V) := ⟨hyK, hyU, hyV⟩
        rw [h_empty] at this
        exact this
    have hA_cl : IsClosed A := hK_closed.sdiff hV
    have hB_cl : IsClosed B := hK_closed.sdiff hU
    have hAB_disj : Disjoint A B := by
      rw [Set.disjoint_iff_inter_eq_empty, hA_eq, hB_eq]
      ext y
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨hyK, hyU⟩, ⟨_, hyV⟩⟩
      have : y ∈ K ∩ (U ∩ V) := ⟨hyK, hyU, hyV⟩
      rw [h_empty] at this
      exact this
    rcases normal_separation hA_cl hB_cl hAB_disj with ⟨U', V', hU', hV', hAU', hBV', hUV'_disj⟩
    have hK_cov' : K ⊆ U' ∪ V' := by
      intro y hyK
      rcases hK_cov hyK with hyU | hyV
      · left; exact hAU' (hA_eq.symm ▸ ⟨hyK, hyU⟩)
      · right; exact hBV' (hB_eq.symm ▸ ⟨hyK, hyV⟩)
    rcases h_open_tail (hU'.union hV') hK_cov' with ⟨n, hCn_sub⟩
    have hCn_U' : (C n ∩ U').Nonempty := by
      rcases hKU with ⟨a, haK, haU⟩
      have haCn : a ∈ C n := by
        rw [hK_def, Set.mem_iInter] at haK
        exact haK n
      exact ⟨a, haCn, hAU' (hA_eq.symm ▸ ⟨haK, haU⟩)⟩
    have hCn_V' : (C n ∩ V').Nonempty := by
      rcases hKV with ⟨b₀, hbK, hbV⟩
      have hbCn : b₀ ∈ C n := by
        rw [hK_def, Set.mem_iInter] at hbK
        exact hbK n
      exact ⟨b₀, hbCn, hBV' (hB_eq.symm ▸ ⟨hbK, hbV⟩)⟩
    rcases (hC_conn n).isPreconnected U' V' hU' hV' hCn_sub hCn_U' hCn_V' with ⟨w, _, hwU', hwV'⟩
    exact Set.disjoint_left.mp hUV'_disj hwU' hwV'
  have h_dist : Filter.Tendsto (fun t => Metric.infDist (z t) K) Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set W : Set Vec3 := {y : Vec3 | Metric.infDist y K < ε}
    have hW_open : IsOpen W := isOpen_lt (Metric.continuous_infDist_pt K) continuous_const
    have hKW : K ⊆ W := by
      intro y hy
      show Metric.infDist y K < ε
      rw [Metric.infDist_zero_of_mem hy]
      exact hε
    rcases h_open_tail hW_open hKW with ⟨n, hCn_sub⟩
    refine ⟨(n : ℝ), fun t ht => ?_⟩
    have hzt_Cn : z t ∈ C n := subset_closure ⟨t, ht, rfl⟩
    have hzt_W : Metric.infDist (z t) K < ε := hCn_sub hzt_Cn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
    exact hzt_W
  exact ⟨⟨T_entry, hT_nn, h_conf⟩, hK_ne, hK_comp, ⟨hK_ne, hK_preconn⟩, h_dist⟩

end
