import C1EulerLiouville.Defs
import C1EulerLiouville.AnalyticBridge
import C1EulerLiouville.FlowCutoff
import C1EulerLiouville.FlowVariational

open scoped InnerProductSpace NNReal Topology Classical
open Filter Metric Set

noncomputable section

namespace FlowConstruction

private lemma contDiff_one_of_fderiv_cont {F : Vec3 → Vec3}
    (hd : Differentiable ℝ F) (hc : Continuous (fderiv ℝ F)) :
    ContDiff ℝ 1 F :=
  contDiff_one_iff_fderiv.mpr ⟨hd, hc⟩

private structure BoxFlowData (B : Vec3 → Vec3) (R T : ℝ) where
  α : Vec3 → ℝ → Vec3
  Y : ℝ → Vec3 → (Vec3 →L[ℝ] Vec3)
  h_ode : ∀ x ∈ closedBall (0 : Vec3) R, α x 0 = x ∧
    ContinuousOn (α x) (Icc (-(T + 1)) (T + 1)) ∧
    ∀ t ∈ Ioo (-(T + 1)) (T + 1), HasDerivAt (α x) (B (α x t)) t
  h_joint : ContinuousOn (fun p : ℝ × Vec3 => α p.2 p.1) (Icc (-T) T ×ˢ closedBall (0 : Vec3) R)
  hY_cont : ContinuousOn (fun p : ℝ × Vec3 => Y p.1 p.2) (Icc (-T) T ×ˢ closedBall (0 : Vec3) R)
  h_fderiv : ∀ x ∈ ball (0 : Vec3) R, ∀ t ∈ Ioo (-T) T, HasFDerivAt (fun y => α y t) (Y t x) x
  hY_var : ∀ x ∈ closedBall (0 : Vec3) R, ∀ t ∈ Ioo (-T) T,
    HasDerivAt (fun s => Y s x) ((fderiv ℝ B (α x t)).comp (Y t x)) t

private theorem exists_box_flow_data {B : Vec3 → Vec3} (hB : ContDiff ℝ 1 B)
    {C : ℝ} (hC : 0 < C) (hB_lin : ∀ y : Vec3, ‖B y‖ ≤ C * (1 + ‖y‖))
    (n : ℕ) : Nonempty (BoxFlowData B ((n : ℝ) + 2) ((n : ℝ) + 2)) := by
  set R : ℝ := (n : ℝ) + 2
  set T : ℝ := (n : ℝ) + 2
  set M : ℝ := FlowCutoff.aprioriRadius C R (T + 1)
  have hM_nn : 0 ≤ M := FlowCutoff.aprioriRadius_nonneg
  set G := FlowCutoff.cutoffField B M
  have hG : ContDiff ℝ 1 G := FlowCutoff.cutoffField_contDiff hB M
  rcases FlowCutoff.cutoffField_global_bounds hB hM_nn with ⟨L, K, hK_pos, hL, hK, hLip, hUC⟩
  rcases FlowVariational.exists_box_c1_flow hG hK_pos hL hK hLip hUC (by positivity : 0 < R)
    (by positivity : 0 < T) with ⟨α, Y, hα_G, hα_joint, hY_cont, h_fderiv, hY_var_G⟩
  have hG_lin : ∀ y : Vec3, ‖G y‖ ≤ C * (1 + ‖y‖) :=
    fun y => (FlowCutoff.cutoffField_norm_le M y).trans (hB_lin y)
  have hα_in_M : ∀ x ∈ closedBall (0 : Vec3) R, ∀ t ∈ Icc (-(T + 1)) (T + 1), ‖α x t‖ ≤ M := by
    intro x hx t ht
    have hx_norm : ‖x‖ ≤ R := by rwa [mem_closedBall, dist_zero_right] at hx
    exact FlowCutoff.two_sided_linear_growth_bound hC (by positivity : 0 ≤ T + 1) hG_lin
      (by rw [(hα_G x hx).1]; exact hx_norm)
      (hα_G x hx).2.1
      (hα_G x hx).2.2 t ht
  exact ⟨{
    α := α
    Y := Y
    h_ode := fun x hx => ⟨(hα_G x hx).1, (hα_G x hx).2.1, fun t ht => by
      have hle : ‖α x t‖ ≤ M + 1 := by
        linarith [hα_in_M x hx t (Ioo_subset_Icc_self ht)]
      have heq : G (α x t) = B (α x t) := FlowCutoff.cutoffField_eq_of_le hM_nn hle
      exact heq ▸ (hα_G x hx).2.2 t ht⟩
    h_joint := hα_joint
    hY_cont := hY_cont
    h_fderiv := h_fderiv
    hY_var := fun x hx t ht => by
      have ht1 : t ∈ Icc (-(T + 1)) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hlt : ‖α x t‖ < M + 1 := by linarith [hα_in_M x hx t ht1]
      have heq : fderiv ℝ G (α x t) = fderiv ℝ B (α x t) :=
        FlowCutoff.fderiv_cutoffField_eq_of_lt hM_nn hlt
      exact heq ▸ hY_var_G x hx t ht
  }⟩

private theorem ode_unique_c1_on_Ioo {B : Vec3 → Vec3} (hB : ContDiff ℝ 1 B)
    {T : ℝ} (hT : 0 < T) {γ₁ γ₂ : ℝ → Vec3}
    (h1 : ∀ t ∈ Ioo (-T) T, HasDerivAt γ₁ (B (γ₁ t)) t)
    (h2 : ∀ t ∈ Ioo (-T) T, HasDerivAt γ₂ (B (γ₂ t)) t)
    (h0 : γ₁ 0 = γ₂ 0) :
    EqOn γ₁ γ₂ (Ioo (-T) T) := by
  intro t ht
  set T' : ℝ := (|t| + T) / 2
  have hT'_pos : 0 < T' := by positivity
  have hT'_lt : T' < T := by
    have habs : |t| < T := abs_lt.mpr ht
    dsimp [T']; linarith
  have ht_in : t ∈ Ioo (-T') T' := by
    have habs : |t| < T := abs_lt.mpr ht
    exact ⟨by dsimp [T']; linarith [neg_abs_le t], by dsimp [T']; linarith [le_abs_self t]⟩
  have h0_in : (0 : ℝ) ∈ Ioo (-T') T' := ⟨by linarith, by linarith⟩
  have h1_cont : ContinuousOn γ₁ (Icc (-T') T') :=
    fun s hs => (h1 s ⟨by linarith [hs.1], by linarith [hs.2]⟩).continuousAt.continuousWithinAt
  have h2_cont : ContinuousOn γ₂ (Icc (-T') T') :=
    fun s hs => (h2 s ⟨by linarith [hs.1], by linarith [hs.2]⟩).continuousAt.continuousWithinAt
  rcases (isCompact_Icc.image_of_continuousOn h1_cont.norm).bddAbove with ⟨M₁, hM₁⟩
  rcases (isCompact_Icc.image_of_continuousOn h2_cont.norm).bddAbove with ⟨M₂, hM₂⟩
  set M : ℝ := max 0 (max M₁ M₂) + 1
  have hM_nn : 0 ≤ M := by positivity
  rcases FlowCutoff.cutoffField_global_bounds hB hM_nn with ⟨_, K, _, _, _, hLip, _⟩
  have hB_lip : LipschitzOnWith K B (closedBall (0 : Vec3) M) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [mem_closedBall, dist_zero_right] at hx hy
    rw [← FlowCutoff.cutoffField_eq_of_le (B := B) hM_nn (by linarith : ‖x‖ ≤ M + 1),
        ← FlowCutoff.cutoffField_eq_of_le (B := B) hM_nn (by linarith : ‖y‖ ≤ M + 1)]
    exact hLip.dist_le_mul x y
  refine ODE_solution_unique_of_mem_Ioo (v := fun _ => B) (s := fun _ => closedBall 0 M) (K := K)
    (fun _ _ => hB_lip) h0_in
    (fun s hs => ⟨h1 s ⟨by linarith [hs.1], by linarith [hs.2]⟩, by
      rw [mem_closedBall, dist_zero_right]
      have hm := hM₁ ⟨s, Ioo_subset_Icc_self hs, rfl⟩
      dsimp [M]; linarith [le_max_right 0 (max M₁ M₂), le_max_left M₁ M₂]⟩)
    (fun s hs => ⟨h2 s ⟨by linarith [hs.1], by linarith [hs.2]⟩, by
      rw [mem_closedBall, dist_zero_right]
      have hm := hM₂ ⟨s, Ioo_subset_Icc_self hs, rfl⟩
      dsimp [M]; linarith [le_max_right 0 (max M₁ M₂), le_max_right M₁ M₂]⟩)
    h0 ht_in

private def boxIdx (t : ℝ) (x : Vec3) : ℕ :=
  max (Nat.ceil |t|) (Nat.ceil ‖x‖)

private theorem abs_t_le_boxIdx (t : ℝ) (x : Vec3) : |t| ≤ (boxIdx t x : ℝ) :=
  (Nat.le_ceil |t|).trans (Nat.cast_le.mpr (le_max_left _ _))

private theorem norm_x_le_boxIdx (t : ℝ) (x : Vec3) : ‖x‖ ≤ (boxIdx t x : ℝ) :=
  (Nat.le_ceil ‖x‖).trans (Nat.cast_le.mpr (le_max_right _ _))

theorem nonempty_complete_flow_of_linear_growth {B : Vec3 → Vec3} (hB : ContDiff ℝ 1 B)
    {C : ℝ} (hC : 0 < C) (hB_lin : ∀ y : Vec3, ‖B y‖ ≤ C * (1 + ‖y‖)) :
    Nonempty (CompleteC1Flow B) := by
  have h_all : ∀ n : ℕ, ∃ b_n : BoxFlowData B ((n : ℝ) + 2) ((n : ℝ) + 2), True :=
    fun n => ⟨Classical.choice (exists_box_flow_data hB hC hB_lin n), trivial⟩
  choose box _ using h_all
  obtain ⟨Φ, hΦ_def⟩ : ∃ Φ : ℝ → Vec3 → Vec3, Φ = fun t x => (box (boxIdx t x)).α x t := ⟨_, rfl⟩
  have hΦ_apply : ∀ t x, Φ t x = (box (boxIdx t x)).α x t := fun t x => congrFun (congrFun hΦ_def t) x
  have h_idx_t : ∀ (t : ℝ) (x : Vec3),
      t ∈ Ioo (-(((boxIdx t x : ℝ) + 2) + 1)) (((boxIdx t x : ℝ) + 2) + 1) := fun t x =>
    ⟨by linarith [neg_abs_le t, abs_t_le_boxIdx t x],
     by linarith [le_abs_self t, abs_t_le_boxIdx t x]⟩
  have h_idx_x : ∀ (t : ℝ) (x : Vec3), x ∈ closedBall (0 : Vec3) ((boxIdx t x : ℝ) + 2) := by
    intro t x
    rw [mem_closedBall, dist_zero_right]
    linarith [norm_x_le_boxIdx t x]
  have hΦ_eq_box : ∀ (n : ℕ) (t : ℝ) (x : Vec3),
      t ∈ Ioo (-(((n : ℝ) + 2) + 1)) (((n : ℝ) + 2) + 1) →
      x ∈ closedBall (0 : Vec3) ((n : ℝ) + 2) →
      Φ t x = (box n).α x t := by
    intro n t x ht hx
    rw [hΦ_apply]
    set m := boxIdx t x
    set T_min : ℝ := min (((m : ℝ) + 2) + 1) (((n : ℝ) + 2) + 1)
    have hT_pos : 0 < T_min := lt_min (by positivity) (by positivity)
    have hmt := h_idx_t t x
    have ht_min : t ∈ Ioo (-T_min) T_min := by
      refine ⟨?_, lt_min hmt.2 ht.2⟩
      by_cases hmn : ((m : ℝ) + 2) + 1 ≤ ((n : ℝ) + 2) + 1
      · dsimp [T_min]; rw [min_eq_left hmn]; exact hmt.1
      · dsimp [T_min]; rw [min_eq_right (le_of_not_ge hmn)]; exact ht.1
    exact ode_unique_c1_on_Ioo hB hT_pos
      (fun s hs => ((box m).h_ode x (h_idx_x t x)).2.2 s
        ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩)
      (fun s hs => ((box n).h_ode x hx).2.2 s
        ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hs.1, lt_of_lt_of_le hs.2 (min_le_right _ _)⟩)
      (by rw [((box m).h_ode x (h_idx_x t x)).1, ((box n).h_ode x hx).1]) ht_min
  have h_zero : ∀ x : Vec3, Φ 0 x = x := by
    intro x
    rw [hΦ_apply]
    exact ((box (boxIdx 0 x)).h_ode x (h_idx_x 0 x)).1
  have h_ode : ∀ (t : ℝ) (x : Vec3), HasDerivAt (fun s => Φ s x) (B (Φ t x)) t := by
    intro t x
    set n := boxIdx t x
    have hx := h_idx_x t x
    have ht := h_idx_t t x
    have hd := ((box n).h_ode x hx).2.2 t ht
    rw [← hΦ_eq_box n t x ht hx] at hd
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact hΦ_eq_box n s x hs hx
  have h_add : ∀ (t s : ℝ) (x : Vec3), Φ (t + s) x = Φ t (Φ s x) := by
    intro t s x
    set T_b : ℝ := |t| + 1
    have hT_b : 0 < T_b := by positivity
    have ht_in : t ∈ Ioo (-T_b) T_b :=
      ⟨by dsimp [T_b]; linarith [neg_abs_le t], by dsimp [T_b]; linarith [le_abs_self t]⟩
    exact ode_unique_c1_on_Ioo hB hT_b
      (γ₁ := fun τ => Φ (τ + s) x) (γ₂ := fun τ => Φ τ (Φ s x))
      (fun τ _ => by
        have hc := (h_ode (τ + s) x).hasFDerivAt.comp_hasDerivAt τ ((hasDerivAt_id τ).add_const s)
        exact hc.congr_deriv (by simp))
      (fun τ _ => h_ode τ (Φ s x))
      (by rw [zero_add, h_zero (Φ s x)]) ht_in
  have h_cont_joint : Continuous (Function.uncurry Φ) := by
    rw [continuous_iff_continuousAt]
    intro p
    set n := boxIdx p.1 p.2
    have hopen : IsOpen (Ioo (-((n : ℝ) + 2)) ((n : ℝ) + 2) ×ˢ ball (0 : Vec3) ((n : ℝ) + 2)) :=
      isOpen_Ioo.prod isOpen_ball
    have hp_in : p ∈ Ioo (-((n : ℝ) + 2)) ((n : ℝ) + 2) ×ˢ ball (0 : Vec3) ((n : ℝ) + 2) := by
      refine ⟨⟨by linarith [neg_abs_le p.1, abs_t_le_boxIdx p.1 p.2],
               by linarith [le_abs_self p.1, abs_t_le_boxIdx p.1 p.2]⟩, ?_⟩
      rw [mem_ball, dist_zero_right]
      linarith [norm_x_le_boxIdx p.1 p.2]
    have hcont_at_box : ContinuousAt (fun q : ℝ × Vec3 => (box n).α q.2 q.1) p :=
      (box n).h_joint.continuousAt
        (prod_mem_nhds (Icc_mem_nhds hp_in.1.1 hp_in.1.2) (closedBall_mem_nhds_of_mem hp_in.2))
    refine hcont_at_box.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hp_in] with q hq
    exact hΦ_eq_box n q.1 q.2 ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩
      (ball_subset_closedBall hq.2)
  have h_fderiv_box : ∀ (n : ℕ) (t : ℝ) (x : Vec3),
      t ∈ Ioo (-((n : ℝ) + 2)) ((n : ℝ) + 2) →
      x ∈ ball (0 : Vec3) ((n : ℝ) + 2) →
      HasFDerivAt (Φ t) ((box n).Y t x) x := by
    intro n t x ht hx
    have hf := (box n).h_fderiv x hx t ht
    refine hf.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact hΦ_eq_box n t y ⟨by linarith [ht.1], by linarith [ht.2]⟩ (ball_subset_closedBall hy)
  have h_cont_fderiv_joint : Continuous (fun p : ℝ × Vec3 => fderiv ℝ (Φ p.1) p.2) := by
    rw [continuous_iff_continuousAt]
    intro p
    set n := boxIdx p.1 p.2
    have hopen : IsOpen (Ioo (-((n : ℝ) + 2)) ((n : ℝ) + 2) ×ˢ ball (0 : Vec3) ((n : ℝ) + 2)) :=
      isOpen_Ioo.prod isOpen_ball
    have hp_in : p ∈ Ioo (-((n : ℝ) + 2)) ((n : ℝ) + 2) ×ˢ ball (0 : Vec3) ((n : ℝ) + 2) := by
      refine ⟨⟨by linarith [neg_abs_le p.1, abs_t_le_boxIdx p.1 p.2],
               by linarith [le_abs_self p.1, abs_t_le_boxIdx p.1 p.2]⟩, ?_⟩
      rw [mem_ball, dist_zero_right]
      linarith [norm_x_le_boxIdx p.1 p.2]
    have hcont_Y : ContinuousAt (fun q : ℝ × Vec3 => (box n).Y q.1 q.2) p :=
      (box n).hY_cont.continuousAt
        (prod_mem_nhds (Icc_mem_nhds hp_in.1.1 hp_in.1.2) (closedBall_mem_nhds_of_mem hp_in.2))
    refine hcont_Y.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hp_in] with q hq
    exact (h_fderiv_box n q.1 q.2 hq.1 hq.2).fderiv
  have h_diff_space : ∀ (t : ℝ), Differentiable ℝ (Φ t) := by
    intro t x
    set n := boxIdx t x
    exact (h_fderiv_box n t x
      ⟨by linarith [neg_abs_le t, abs_t_le_boxIdx t x],
       by linarith [le_abs_self t, abs_t_le_boxIdx t x]⟩
      (by rw [mem_ball, dist_zero_right]; linarith [norm_x_le_boxIdx t x])).differentiableAt
  have h_contDiff_space : ∀ t : ℝ, ContDiff ℝ 1 (Φ t) :=
    fun t => contDiff_one_of_fderiv_cont (h_diff_space t)
      (h_cont_fderiv_joint.comp (continuous_const.prodMk continuous_id))
  have h_var_ode : ∀ (t : ℝ) (x : Vec3),
      HasDerivAt (fun s => fderiv ℝ (Φ s) x) ((fderiv ℝ B (Φ t x)).comp (fderiv ℝ (Φ t) x)) t := by
    intro t x
    set n := boxIdx t x
    have ht_in : t ∈ Ioo (-((n : ℝ) + 2)) ((n : ℝ) + 2) :=
      ⟨by linarith [neg_abs_le t, abs_t_le_boxIdx t x],
       by linarith [le_abs_self t, abs_t_le_boxIdx t x]⟩
    have hx_ball : x ∈ ball (0 : Vec3) ((n : ℝ) + 2) := by
      rw [mem_ball, dist_zero_right]; linarith [norm_x_le_boxIdx t x]
    have hd := (box n).hY_var x (ball_subset_closedBall hx_ball) t ht_in
    have hΦ_eq : Φ t x = (box n).α x t :=
      hΦ_eq_box n t x ⟨by linarith [ht_in.1], by linarith [ht_in.2]⟩ (ball_subset_closedBall hx_ball)
    have hf_eq : fderiv ℝ (Φ t) x = (box n).Y t x := (h_fderiv_box n t x ht_in hx_ball).fderiv
    rw [← hΦ_eq, ← hf_eq] at hd
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds ht_in] with s hs
    exact (h_fderiv_box n s x hs hx_ball).fderiv
  exact ⟨{
    Φ := Φ
    h_zero := h_zero
    h_add := h_add
    h_cont_joint := h_cont_joint
    h_contDiff_space := h_contDiff_space
    h_cont_fderiv_joint := h_cont_fderiv_joint
    h_ode := h_ode
    h_var_ode := h_var_ode
  }⟩

end FlowConstruction

/-! ### Frozen Export 38: Complete `C^1` Flow (`build_complete_c1_flow`) -/

noncomputable def build_complete_c1_flow {b : ℝ} (hb : 0 < b) {V : Vec3 → Vec3}
    (hV : ContDiff ℝ 1 V) (hsub : Sublinear V) : CompleteC1Flow (drift b V) := by
  apply Classical.choice
  rcases FlowCutoff.drift_linear_growth hb hV hsub with ⟨C, hC, hB_lin⟩
  exact FlowConstruction.nonempty_complete_flow_of_linear_growth (contDiff_drift b hV) hC hB_lin

end
