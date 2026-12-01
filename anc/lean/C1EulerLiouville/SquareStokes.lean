import C1EulerLiouville.Defs
import C1EulerLiouville.BridgeLemmas
import C1EulerLiouville.AlgebraAndSuite7
import C1EulerLiouville.JacobiFormula
import C1EulerLiouville.SmoothMollifier
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.Prod

open scoped InnerProductSpace Matrix Topology Interval
open Filter Metric Set MeasureTheory

noncomputable section

namespace SquareStokes

def e1_2 : Vec2 := EuclideanSpace.single 0 1
def e2_2 : Vec2 := EuclideanSpace.single 1 1
def pt2 (u v : ℝ) : Vec2 := u • e1_2 + v • e2_2

theorem hasDerivAt_pt2_u (u v : ℝ) : HasDerivAt (fun s => pt2 s v) e1_2 u := by
  unfold pt2
  exact (((hasDerivAt_id u).smul_const e1_2).add (hasDerivAt_const u (v • e2_2))).congr_deriv
    (by simp)

theorem hasDerivAt_pt2_v (u v : ℝ) : HasDerivAt (fun s => pt2 u s) e2_2 v := by
  unfold pt2
  exact ((hasDerivAt_const v (u • e1_2)).add ((hasDerivAt_id v).smul_const e2_2)).congr_deriv
    (by simp)

theorem norm_e1_2 : ‖e1_2‖ = 1 := by simp [e1_2]
theorem norm_e2_2 : ‖e2_2‖ = 1 := by simp [e2_2]

theorem norm_pt2_le {u v r : ℝ} (hu : u ∈ Icc 0 r) (hv : v ∈ Icc 0 r) :
    ‖pt2 u v‖ ≤ 2 * r := by
  unfold pt2
  calc
    ‖u • e1_2 + v • e2_2‖ ≤ ‖u • e1_2‖ + ‖v • e2_2‖ := norm_add_le _ _
    _ = |u| * ‖e1_2‖ + |v| * ‖e2_2‖ := by simp [norm_smul]
    _ = u + v := by
      rw [norm_e1_2, norm_e2_2, mul_one, mul_one, abs_of_nonneg hu.1, abs_of_nonneg hv.1]
    _ ≤ 2 * r := by linarith [hu.2, hv.2]

theorem continuous_curl3 {B : Vec3 → Vec3} (hB : ContDiff ℝ 1 B) :
    Continuous (curl3 B) := by
  have hdf := hB.continuous_fderiv one_ne_zero
  have h_i : ∀ i : Fin 3, Continuous (fun y => toFun3 (curl3 B y) i) := by
    intro i
    fin_cases i <;> dsimp only
    · change Continuous (fun y => fderivToMat3 (fderiv ℝ B y) 2 1 - fderivToMat3 (fderiv ℝ B y) 1 2)
      simp only [JacobiFormula.fderivToMat3_apply]
      exact (Continuous.inner continuous_const (hdf.clm_apply continuous_const)).sub
        (Continuous.inner continuous_const (hdf.clm_apply continuous_const))
    · change Continuous (fun y => fderivToMat3 (fderiv ℝ B y) 0 2 - fderivToMat3 (fderiv ℝ B y) 2 0)
      simp only [JacobiFormula.fderivToMat3_apply]
      exact (Continuous.inner continuous_const (hdf.clm_apply continuous_const)).sub
        (Continuous.inner continuous_const (hdf.clm_apply continuous_const))
    · change Continuous (fun y => fderivToMat3 (fderiv ℝ B y) 1 0 - fderivToMat3 (fderiv ℝ B y) 0 1)
      simp only [JacobiFormula.fderivToMat3_apply]
      exact (Continuous.inner continuous_const (hdf.clm_apply continuous_const)).sub
        (Continuous.inner continuous_const (hdf.clm_apply continuous_const))
  have heq : curl3 B = fun y => (EuclideanSpace.equiv (Fin 3) ℝ).symm (fun i => toFun3 (curl3 B y) i) := by
    ext y i
    rfl
  rw [heq]
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi h_i)

theorem continuous_cross3 : Continuous (fun q : Vec3 × Vec3 => cross3 q.1 q.2) := by
  have hc_coord : ∀ j : Fin 3, Continuous (fun v : Vec3 => toFun3 v j) :=
    fun j => (continuous_apply j).comp (EuclideanSpace.equiv (Fin 3) ℝ).continuous
  have h_i : ∀ i : Fin 3, Continuous (fun q : Vec3 × Vec3 => toFun3 (cross3 q.1 q.2) i) := by
    intro i
    fin_cases i <;> dsimp only
    · change Continuous (fun q : Vec3 × Vec3 => toFun3 q.1 1 * toFun3 q.2 2 - toFun3 q.1 2 * toFun3 q.2 1)
      exact (((hc_coord 1).comp continuous_fst).mul ((hc_coord 2).comp continuous_snd)).sub
        (((hc_coord 2).comp continuous_fst).mul ((hc_coord 1).comp continuous_snd))
    · change Continuous (fun q : Vec3 × Vec3 => toFun3 q.1 2 * toFun3 q.2 0 - toFun3 q.1 0 * toFun3 q.2 2)
      exact (((hc_coord 2).comp continuous_fst).mul ((hc_coord 0).comp continuous_snd)).sub
        (((hc_coord 0).comp continuous_fst).mul ((hc_coord 2).comp continuous_snd))
    · change Continuous (fun q : Vec3 × Vec3 => toFun3 q.1 0 * toFun3 q.2 1 - toFun3 q.1 1 * toFun3 q.2 0)
      exact (((hc_coord 0).comp continuous_fst).mul ((hc_coord 1).comp continuous_snd)).sub
        (((hc_coord 1).comp continuous_fst).mul ((hc_coord 0).comp continuous_snd))
  have heq : (fun q : Vec3 × Vec3 => cross3 q.1 q.2) =
      fun q => (EuclideanSpace.equiv (Fin 3) ℝ).symm (fun i => toFun3 (cross3 q.1 q.2) i) := by
    ext q i; rfl
  rw [heq]
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi h_i)

/-- Continuity of `u ↦ ∫ v in 0..r, g u v` when `uncurry g` is continuous. -/
theorem continuous_inner_intervalIntegral (r : ℝ) {g : ℝ → ℝ → ℝ}
    (hg : Continuous (Function.uncurry g)) :
    Continuous (fun u : ℝ => ∫ v in (0 : ℝ)..r, g u v) := by
  rw [Metric.continuous_iff]
  intro u₀ ε hε
  have hbox : IsCompact (closedBall u₀ 1 ×ˢ uIcc (0 : ℝ) r) :=
    (isCompact_closedBall u₀ 1).prod isCompact_uIcc
  have huc := hbox.uniformContinuousOn_of_continuous hg.continuousOn
  rcases Metric.uniformContinuousOn_iff.mp huc (ε / (|r| + 1)) (by positivity) with ⟨δ, hδ_pos, hδ⟩
  refine ⟨min δ 1, lt_min hδ_pos one_pos, fun u hu => ?_⟩
  have hint1 : IntervalIntegrable (g u) volume 0 r :=
    (hg.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 r
  have hint2 : IntervalIntegrable (g u₀) volume 0 r :=
    (hg.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 r
  rw [dist_eq_norm, ← intervalIntegral.integral_sub hint1 hint2]
  have hle : ‖∫ v in (0 : ℝ)..r, (g u v - g u₀ v)‖ ≤ (ε / (|r| + 1)) * |r - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun v hv => ?_
    have hd := hδ (u, v) ⟨ball_subset_closedBall (lt_of_lt_of_le hu (min_le_right _ _)), uIoc_subset_uIcc hv⟩
      (u₀, v) ⟨mem_closedBall_self zero_le_one, uIoc_subset_uIcc hv⟩
      (by rw [Prod.dist_eq, dist_self]; exact max_lt (lt_of_lt_of_le hu (min_le_left _ _)) hδ_pos)
    rw [dist_eq_norm] at hd
    exact hd.le
  rw [sub_zero] at hle
  have hlt : (ε / (|r| + 1)) * |r| < (ε / (|r| + 1)) * (|r| + 1) :=
    mul_lt_mul_of_pos_left (by linarith) (by positivity)
  have hcanc : (ε / (|r| + 1)) * (|r| + 1) = ε := by
    field_simp [(by positivity : (0 : ℝ) < |r| + 1).ne']
  linarith

/-- Double interval integral difference bound on `[0, r]²` (`0 ≤ r`). -/
theorem abs_double_integral_sub_le {r C : ℝ} (hr : 0 ≤ r) (hC : 0 ≤ C)
    {g₁ g₂ : ℝ → ℝ → ℝ} (hg₁ : Continuous (Function.uncurry g₁))
    (hg₂ : Continuous (Function.uncurry g₂))
    (hbnd : ∀ u ∈ Icc 0 r, ∀ v ∈ Icc 0 r, |g₁ u v - g₂ u v| ≤ C) :
    |(∫ u in (0 : ℝ)..r, ∫ v in (0 : ℝ)..r, g₁ u v) -
      (∫ u in (0 : ℝ)..r, ∫ v in (0 : ℝ)..r, g₂ u v)| ≤ C * r ^ 2 := by
  let _ := hC
  have ho1 := (continuous_inner_intervalIntegral r hg₁).intervalIntegrable (μ := volume) 0 r
  have ho2 := (continuous_inner_intervalIntegral r hg₂).intervalIntegrable (μ := volume) 0 r
  rw [← intervalIntegral.integral_sub ho1 ho2, ← Real.norm_eq_abs]
  have h_outer : ‖∫ u in (0 : ℝ)..r, ((∫ v in (0 : ℝ)..r, g₁ u v) - ∫ v in (0 : ℝ)..r, g₂ u v)‖ ≤
      (C * r) * |r - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
    rw [uIoc_of_le hr] at hu
    have hi1 : IntervalIntegrable (g₁ u) volume 0 r :=
      (hg₁.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 r
    have hi2 : IntervalIntegrable (g₂ u) volume 0 r :=
      (hg₂.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 r
    rw [← intervalIntegral.integral_sub hi1 hi2]
    have h_inner : ‖∫ v in (0 : ℝ)..r, (g₁ u v - g₂ u v)‖ ≤ C * |r - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun v hv => ?_
      rw [uIoc_of_le hr] at hv
      rw [Real.norm_eq_abs]
      exact hbnd u (Ioc_subset_Icc_self hu) v (Ioc_subset_Icc_self hv)
    simpa [sub_zero, abs_of_nonneg hr] using h_inner
  rw [sub_zero, abs_of_nonneg hr] at h_outer
  linarith [show C * r * r = C * r ^ 2 by ring]

private lemma inner_fderiv_skew_eq_curl_cross (W : Vec3 → Vec3) (y a b_vec : Vec3) :
    ⟪(fderiv ℝ W y) a, b_vec⟫_ℝ - ⟪(fderiv ℝ W y) b_vec, a⟫_ℝ =
      ⟪curl3 W y, cross3 a b_vec⟫_ℝ := by
  rw [inner_eq_dotProduct3, inner_eq_dotProduct3, inner_eq_dotProduct3,
    toFun3_apply_clm, toFun3_apply_clm]
  change dotProduct (jac W y *ᵥ toFun3 a) (toFun3 b_vec) -
      dotProduct (jac W y *ᵥ toFun3 b_vec) (toFun3 a) =
    dotProduct (toFun3 (axialVec (jac W y))) (toFun3 (cross3 a b_vec))
  simp [axialVec, cross3, crossProduct, Matrix.mulVec, dotProduct, toFun3, ofFun3,
    Fin.sum_univ_three]
  ring

private lemma intervalIntegral_swap_square {r : ℝ} (hr : 0 ≤ r) {g : ℝ → ℝ → ℝ}
    (hg : Continuous (Function.uncurry g)) :
    (∫ v in (0 : ℝ)..r, ∫ u in (0 : ℝ)..r, g u v) =
      ∫ u in (0 : ℝ)..r, ∫ v in (0 : ℝ)..r, g u v := by
  simp only [intervalIntegral.integral_of_le hr]
  set μ_r : Measure ℝ := volume.restrict (Ioc 0 r)
  have hcomp : IsCompact (Icc (0 : ℝ) r ×ˢ Icc (0 : ℝ) r) := isCompact_Icc.prod isCompact_Icc
  have hint_prod : Integrable (Function.uncurry fun v u => g u v) (μ_r.prod μ_r) := by
    have hswap_cont : Continuous (Function.uncurry fun v u => g u v) := hg.comp continuous_swap
    have hint_cl2 : IntegrableOn (Function.uncurry fun v u => g u v)
        (Icc (0 : ℝ) r ×ˢ Icc (0 : ℝ) r) (volume.prod volume) :=
      hswap_cont.continuousOn.integrableOn_compact hcomp
    have hint_ioc := hint_cl2.mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    rwa [IntegrableOn, ← Measure.prod_restrict] at hint_ioc
  exact MeasureTheory.integral_integral_swap hint_prod

def sqBdry (W : Vec3 → Vec3) (σ : Vec2 → Vec3) (r : ℝ) : ℝ :=
  (∫ u in (0 : ℝ)..r, ⟪W (σ (pt2 u 0)), (fderiv ℝ σ (pt2 u 0)) e1_2⟫_ℝ) +
    (∫ v in (0 : ℝ)..r, ⟪W (σ (pt2 r v)), (fderiv ℝ σ (pt2 r v)) e2_2⟫_ℝ) -
    (∫ u in (0 : ℝ)..r, ⟪W (σ (pt2 u r)), (fderiv ℝ σ (pt2 u r)) e1_2⟫_ℝ) -
    (∫ v in (0 : ℝ)..r, ⟪W (σ (pt2 0 v)), (fderiv ℝ σ (pt2 0 v)) e2_2⟫_ℝ)

def sqSurf (W : Vec3 → Vec3) (σ : Vec2 → Vec3) (r : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..r, ∫ v in (0 : ℝ)..r,
    ⟪curl3 W (σ (pt2 u v)), cross3 ((fderiv ℝ σ (pt2 u v)) e1_2) ((fderiv ℝ σ (pt2 u v)) e2_2)⟫_ℝ

theorem smooth_square_stokes {W : Vec3 → Vec3} (hW : ContDiff ℝ 2 W)
    {σ : Vec2 → Vec3} (hσ : ContDiff ℝ 2 σ) {r : ℝ} (hr : 0 ≤ r) :
    sqBdry W σ r = sqSurf W σ r := by
  have hW1 : ContDiff ℝ 1 W := hW.of_le one_le_two
  have hσ1 : ContDiff ℝ 1 σ := hσ.of_le one_le_two
  have hW_diff : Differentiable ℝ W := hW1.differentiable one_ne_zero
  have hσ_diff : Differentiable ℝ σ := hσ1.differentiable one_ne_zero
  have hσ_succ : ContDiff ℝ (1 + 1 : ℕ) σ := hσ
  have hDσ_cd : ContDiff ℝ 1 (fderiv ℝ σ) := (contDiff_succ_iff_fderiv.mp hσ_succ).2.2
  have hDσ_diff : Differentiable ℝ (fderiv ℝ σ) := hDσ_cd.differentiable one_ne_zero
  have hpt_cont : Continuous (fun q : ℝ × ℝ => pt2 q.1 q.2) :=
    (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
  set D2u_v : ℝ → ℝ → Vec3 := fun u v => ((fderiv ℝ (fderiv ℝ σ) (pt2 u v)) e1_2) e2_2
  set D2v_u : ℝ → ℝ → Vec3 := fun u v => ((fderiv ℝ (fderiv ℝ σ) (pt2 u v)) e2_2) e1_2
  have h_symm : ∀ (u v : ℝ), D2u_v u v = D2v_u u v := by
    intro u v
    exact ((hσ.contDiffAt (x := pt2 u v)).isSymmSndFDerivAt (by simp)) e1_2 e2_2
  set G_v : ℝ → ℝ → ℝ := fun u v =>
    ⟪(fderiv ℝ W (σ (pt2 u v))) ((fderiv ℝ σ (pt2 u v)) e2_2), (fderiv ℝ σ (pt2 u v)) e1_2⟫_ℝ +
      ⟪W (σ (pt2 u v)), D2v_u u v⟫_ℝ
  set G_u : ℝ → ℝ → ℝ := fun u v =>
    ⟪(fderiv ℝ W (σ (pt2 u v))) ((fderiv ℝ σ (pt2 u v)) e1_2), (fderiv ℝ σ (pt2 u v)) e2_2⟫_ℝ +
      ⟪W (σ (pt2 u v)), D2u_v u v⟫_ℝ
  have hWσ_q : Continuous (fun q : ℝ × ℝ => W (σ (pt2 q.1 q.2))) :=
    hW.continuous.comp (hσ.continuous.comp hpt_cont)
  have hDW_q := (hW1.continuous_fderiv one_ne_zero).comp (hσ.continuous.comp hpt_cont)
  have hDσ_q := hDσ_cd.continuous.comp hpt_cont
  have hDDσ_q := (hDσ_cd.continuous_fderiv one_ne_zero).comp hpt_cont
  have hGu_cont : Continuous (Function.uncurry G_u) :=
    (Continuous.inner (hDW_q.clm_apply (hDσ_q.clm_apply continuous_const))
      (hDσ_q.clm_apply continuous_const)).add
      (Continuous.inner hWσ_q ((hDDσ_q.clm_apply continuous_const).clm_apply continuous_const))
  have hGv_cont : Continuous (Function.uncurry G_v) :=
    (Continuous.inner (hDW_q.clm_apply (hDσ_q.clm_apply continuous_const))
      (hDσ_q.clm_apply continuous_const)).add
      (Continuous.inner hWσ_q ((hDDσ_q.clm_apply continuous_const).clm_apply continuous_const))
  have h_deriv_v : ∀ (u v : ℝ),
      HasDerivAt (fun s => ⟪W (σ (pt2 u s)), (fderiv ℝ σ (pt2 u s)) e1_2⟫_ℝ) (G_v u v) v := by
    intro u v
    have h1 : HasDerivAt (fun s => σ (pt2 u s)) ((fderiv ℝ σ (pt2 u v)) e2_2) v :=
      (hσ_diff (pt2 u v)).hasFDerivAt.comp_hasDerivAt v (hasDerivAt_pt2_v u v)
    have h2 : HasDerivAt (fun s => W (σ (pt2 u s)))
        ((fderiv ℝ W (σ (pt2 u v))) ((fderiv ℝ σ (pt2 u v)) e2_2)) v :=
      (hW_diff (σ (pt2 u v))).hasFDerivAt.comp_hasDerivAt v h1
    have h3_clm : HasDerivAt (fun s => fderiv ℝ σ (pt2 u s))
        ((fderiv ℝ (fderiv ℝ σ) (pt2 u v)) e2_2) v :=
      (hDσ_diff (pt2 u v)).hasFDerivAt.comp_hasDerivAt v (hasDerivAt_pt2_v u v)
    have h3 : HasDerivAt (fun s => (fderiv ℝ σ (pt2 u s)) e1_2) (D2v_u u v) v := by
      simpa [D2v_u] using h3_clm.clm_apply (hasDerivAt_const v e1_2)
    exact (h2.inner ℝ h3).congr_deriv (by dsimp [G_v]; ring)
  have h_deriv_u : ∀ (u v : ℝ),
      HasDerivAt (fun s => ⟪W (σ (pt2 s v)), (fderiv ℝ σ (pt2 s v)) e2_2⟫_ℝ) (G_u u v) u := by
    intro u v
    have h1 : HasDerivAt (fun s => σ (pt2 s v)) ((fderiv ℝ σ (pt2 u v)) e1_2) u :=
      (hσ_diff (pt2 u v)).hasFDerivAt.comp_hasDerivAt u (hasDerivAt_pt2_u u v)
    have h2 : HasDerivAt (fun s => W (σ (pt2 s v)))
        ((fderiv ℝ W (σ (pt2 u v))) ((fderiv ℝ σ (pt2 u v)) e1_2)) u :=
      (hW_diff (σ (pt2 u v))).hasFDerivAt.comp_hasDerivAt u h1
    have h3_clm : HasDerivAt (fun s => fderiv ℝ σ (pt2 s v))
        ((fderiv ℝ (fderiv ℝ σ) (pt2 u v)) e1_2) u :=
      (hDσ_diff (pt2 u v)).hasFDerivAt.comp_hasDerivAt u (hasDerivAt_pt2_u u v)
    have h3 : HasDerivAt (fun s => (fderiv ℝ σ (pt2 s v)) e2_2) (D2u_v u v) u := by
      simpa [D2u_v] using h3_clm.clm_apply (hasDerivAt_const u e2_2)
    exact (h2.inner ℝ h3).congr_deriv (by dsimp [G_u]; ring)
  have h_ftc_v : ∀ u : ℝ,
      ⟪W (σ (pt2 u r)), (fderiv ℝ σ (pt2 u r)) e1_2⟫_ℝ -
        ⟪W (σ (pt2 u 0)), (fderiv ℝ σ (pt2 u 0)) e1_2⟫_ℝ =
      ∫ v in (0 : ℝ)..r, G_v u v := fun u =>
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => h_deriv_v u v)
      ((hGv_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 r)).symm
  have h_ftc_u : ∀ v : ℝ,
      ⟪W (σ (pt2 r v)), (fderiv ℝ σ (pt2 r v)) e2_2⟫_ℝ -
        ⟪W (σ (pt2 0 v)), (fderiv ℝ σ (pt2 0 v)) e2_2⟫_ℝ =
      ∫ u in (0 : ℝ)..r, G_u u v := fun v =>
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => h_deriv_u u v)
      ((hGu_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 r)).symm
  have hint_u0 : IntervalIntegrable (fun u => ⟪W (σ (pt2 u 0)), (fderiv ℝ σ (pt2 u 0)) e1_2⟫_ℝ) volume 0 r := by
    have hpt0 : Continuous (fun u : ℝ => pt2 u 0) := (continuous_id.smul continuous_const).add continuous_const
    exact (Continuous.inner (hW.continuous.comp (hσ.continuous.comp hpt0))
      ((hDσ_cd.continuous.comp hpt0).clm_apply continuous_const)).intervalIntegrable 0 r
  have hint_ur : IntervalIntegrable (fun u => ⟪W (σ (pt2 u r)), (fderiv ℝ σ (pt2 u r)) e1_2⟫_ℝ) volume 0 r := by
    have hptr : Continuous (fun u : ℝ => pt2 u r) := (continuous_id.smul continuous_const).add continuous_const
    exact (Continuous.inner (hW.continuous.comp (hσ.continuous.comp hptr))
      ((hDσ_cd.continuous.comp hptr).clm_apply continuous_const)).intervalIntegrable 0 r
  have hint_vr : IntervalIntegrable (fun v => ⟪W (σ (pt2 r v)), (fderiv ℝ σ (pt2 r v)) e2_2⟫_ℝ) volume 0 r := by
    have hpt_rv : Continuous (fun v : ℝ => pt2 r v) := continuous_const.add (continuous_id.smul continuous_const)
    exact (Continuous.inner (hW.continuous.comp (hσ.continuous.comp hpt_rv))
      ((hDσ_cd.continuous.comp hpt_rv).clm_apply continuous_const)).intervalIntegrable 0 r
  have hint_v0 : IntervalIntegrable (fun v => ⟪W (σ (pt2 0 v)), (fderiv ℝ σ (pt2 0 v)) e2_2⟫_ℝ) volume 0 r := by
    have hpt_0v : Continuous (fun v : ℝ => pt2 0 v) := continuous_const.add (continuous_id.smul continuous_const)
    exact (Continuous.inner (hW.continuous.comp (hσ.continuous.comp hpt_0v))
      ((hDσ_cd.continuous.comp hpt_0v).clm_apply continuous_const)).intervalIntegrable 0 r
  have hbdry_rearr : sqBdry W σ r =
      (∫ v in (0 : ℝ)..r, (⟪W (σ (pt2 r v)), (fderiv ℝ σ (pt2 r v)) e2_2⟫_ℝ -
        ⟪W (σ (pt2 0 v)), (fderiv ℝ σ (pt2 0 v)) e2_2⟫_ℝ)) -
      (∫ u in (0 : ℝ)..r, (⟪W (σ (pt2 u r)), (fderiv ℝ σ (pt2 u r)) e1_2⟫_ℝ -
        ⟪W (σ (pt2 u 0)), (fderiv ℝ σ (pt2 u 0)) e1_2⟫_ℝ)) := by
    unfold sqBdry
    rw [intervalIntegral.integral_sub hint_vr hint_v0,
        intervalIntegral.integral_sub hint_ur hint_u0]
    ring
  rw [hbdry_rearr,
      intervalIntegral.integral_congr (fun v _ => h_ftc_u v),
      intervalIntegral.integral_congr (fun u _ => h_ftc_v u),
      intervalIntegral_swap_square hr hGu_cont]
  have hint_Gu_outer := (continuous_inner_intervalIntegral r hGu_cont).intervalIntegrable (μ := volume) 0 r
  have hint_Gv_outer := (continuous_inner_intervalIntegral r hGv_cont).intervalIntegrable (μ := volume) 0 r
  rw [← intervalIntegral.integral_sub hint_Gu_outer hint_Gv_outer]
  unfold sqSurf
  refine intervalIntegral.integral_congr fun u _ => ?_
  have hint_Gu_inner : IntervalIntegrable (G_u u) volume 0 r :=
    (hGu_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 r
  have hint_Gv_inner : IntervalIntegrable (G_v u) volume 0 r :=
    (hGv_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 r
  rw [← intervalIntegral.integral_sub hint_Gu_inner hint_Gv_inner]
  refine intervalIntegral.integral_congr fun v _ => ?_
  dsimp [G_u, G_v]
  rw [h_symm u v, ← inner_fderiv_skew_eq_curl_cross W (σ (pt2 u v))
    ((fderiv ℝ σ (pt2 u v)) e1_2) ((fderiv ℝ σ (pt2 u v)) e2_2)]
  ring

private lemma norm_curl3_sub_le (L₁ L₂ : Vec3 →L[ℝ] Vec3) :
    ‖axialVec (fderivToMat3 L₁) - axialVec (fderivToMat3 L₂)‖ ≤ 6 * ‖L₁ - L₂‖ := by
  have heq : axialVec (fderivToMat3 L₁) - axialVec (fderivToMat3 L₂) =
      axialVec (fderivToMat3 (L₁ - L₂)) := by
    ext i; fin_cases i <;> simp [axialVec, fderivToMat3, sub_eq_add_neg] <;> ring
  rw [heq]
  set D := L₁ - L₂
  have hentry : ∀ i j : Fin 3, |fderivToMat3 D i j| ≤ ‖D‖ := by
    intro i j
    rw [JacobiFormula.fderivToMat3_apply]
    have hcs := abs_real_inner_le_norm (basisVec i) (D (basisVec j))
    have hbi : ‖basisVec i‖ = 1 := by fin_cases i <;> simp [basisVec]
    have hbj : ‖basisVec j‖ = 1 := by fin_cases j <;> simp [basisVec]
    have hop := D.le_opNorm (basisVec j)
    rw [hbj, mul_one] at hop
    rw [hbi, one_mul] at hcs
    exact hcs.trans hop
  have hc0 : (axialVec (fderivToMat3 D)).ofLp 0 = fderivToMat3 D 2 1 - fderivToMat3 D 1 2 := rfl
  have hc1 : (axialVec (fderivToMat3 D)).ofLp 1 = fderivToMat3 D 0 2 - fderivToMat3 D 2 0 := rfl
  have hc2 : (axialVec (fderivToMat3 D)).ofLp 2 = fderivToMat3 D 1 0 - fderivToMat3 D 0 1 := rfl
  have hsq : ‖axialVec (fderivToMat3 D)‖ ^ 2 ≤ (6 * ‖D‖) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, hc0, hc1, hc2]
    have habs0 : |fderivToMat3 D 2 1 - fderivToMat3 D 1 2| ≤ 2 * ‖D‖ :=
      (abs_sub _ _).trans (by linarith [hentry 2 1, hentry 1 2])
    have habs1 : |fderivToMat3 D 0 2 - fderivToMat3 D 2 0| ≤ 2 * ‖D‖ :=
      (abs_sub _ _).trans (by linarith [hentry 0 2, hentry 2 0])
    have habs2 : |fderivToMat3 D 1 0 - fderivToMat3 D 0 1| ≤ 2 * ‖D‖ :=
      (abs_sub _ _).trans (by linarith [hentry 1 0, hentry 0 1])
    have hs0 := mul_self_le_mul_self (abs_nonneg _) habs0
    have hs1 := mul_self_le_mul_self (abs_nonneg _) habs1
    have hs2 := mul_self_le_mul_self (abs_nonneg _) habs2
    rw [← sq, ← sq, sq_abs] at hs0 hs1 hs2
    nlinarith [norm_nonneg D]
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

private lemma norm_cross3_le (u v : Vec3) : ‖cross3 u v‖ ≤ 2 * ‖u‖ * ‖v‖ := by
  have hsq : ‖cross3 u v‖ ^ 2 ≤ (2 * ‖u‖ * ‖v‖) ^ 2 := by
    nth_rw 1 [EuclideanSpace.real_norm_sq_eq]
    rw [Fin.sum_univ_three, mul_pow, mul_pow, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    have hc0 : (cross3 u v).ofLp 0 = u.ofLp 1 * v.ofLp 2 - u.ofLp 2 * v.ofLp 1 := rfl
    have hc1 : (cross3 u v).ofLp 1 = u.ofLp 2 * v.ofLp 0 - u.ofLp 0 * v.ofLp 2 := rfl
    have hc2 : (cross3 u v).ofLp 2 = u.ofLp 0 * v.ofLp 1 - u.ofLp 1 * v.ofLp 0 := rfl
    rw [hc0, hc1, hc2]
    nlinarith [sq_nonneg (u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1 + u.ofLp 2 * v.ofLp 2),
      sq_nonneg (u.ofLp 0), sq_nonneg (u.ofLp 1), sq_nonneg (u.ofLp 2),
      sq_nonneg (v.ofLp 0), sq_nonneg (v.ofLp 1), sq_nonneg (v.ofLp 2)]
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

private lemma mul_div_cancel_factor {a ε b c : ℝ} (hb : b ≠ 0) (hc : c ≠ 0)
    (h : a * c = b) : a * (ε / b) = ε / c := by
  rw [eq_div_iff hc]
  calc
    a * (ε / b) * c = ε / b * (a * c) := by ring
    _ = ε / b * b := by rw [h]
    _ = ε := div_mul_cancel₀ ε hb

private lemma edge_denom_ineq {r M_B M_DB M_Dσ : ℝ} (hr : 0 ≤ r) (hMB : 1 ≤ M_B)
    (hMDB : 1 ≤ M_DB) (hMDσ : 1 ≤ M_Dσ) :
    2 * (M_Dσ + 1) + M_B ≤ 4 * (r + 1) * ((M_B + 6 * M_DB + 1) * (M_Dσ + 1) ^ 2) := by
  have hS_ge1 : 1 ≤ (M_Dσ + 1) ^ 2 := by nlinarith
  have hS_lin : M_Dσ + 1 ≤ (M_Dσ + 1) ^ 2 := by nlinarith
  have hB_term : M_B ≤ M_B * (M_Dσ + 1) ^ 2 :=
    le_mul_of_one_le_right (by linarith) hS_ge1
  have hD_term : 2 * (M_Dσ + 1) ≤ (6 * M_DB + 1) * (M_Dσ + 1) ^ 2 :=
    mul_le_mul (by linarith) hS_lin (by linarith) (by linarith)
  have h1 : 2 * (M_Dσ + 1) + M_B ≤ (M_B + 6 * M_DB + 1) * (M_Dσ + 1) ^ 2 := by linarith
  have hfac : 1 ≤ 4 * (r + 1) := by linarith
  exact h1.trans (le_mul_of_one_le_left (by positivity) hfac)

private lemma surf_denom_ineq {M_B M_DB M_Dσ : ℝ} (hMB : 1 ≤ M_B)
    (hMDB : 1 ≤ M_DB) (hMDσ : 1 ≤ M_Dσ) :
    24 * (M_Dσ + 1) ^ 2 + 24 * M_DB * (M_Dσ + 1) ≤
      16 * (M_B + 6 * M_DB + 1) * (M_Dσ + 1) ^ 2 := by
  have h1 : 24 * (M_Dσ + 1) ^ 2 ≤ 16 * (M_B + 1) * (M_Dσ + 1) ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hS_lin : M_Dσ + 1 ≤ (M_Dσ + 1) ^ 2 := by nlinarith
  have h2 : 24 * M_DB * (M_Dσ + 1) ≤ 96 * M_DB * (M_Dσ + 1) ^ 2 :=
    mul_le_mul (by linarith) hS_lin (by linarith) (by linarith)
  linarith

theorem continuous_surfIntegrand {B : Vec3 → Vec3} (hB : ContDiff ℝ 1 B)
    {σ : Vec2 → Vec3} (hσ : ContDiff ℝ 1 σ) :
    Continuous (Function.uncurry fun u v : ℝ =>
      ⟪curl3 B (σ (pt2 u v)),
        cross3 ((fderiv ℝ σ (pt2 u v)) e1_2) ((fderiv ℝ σ (pt2 u v)) e2_2)⟫_ℝ) := by
  have hpt : Continuous (fun q : ℝ × ℝ => pt2 q.1 q.2) :=
    (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
  have hcurl_q : Continuous (fun q : ℝ × ℝ => curl3 B (σ (pt2 q.1 q.2))) :=
    (continuous_curl3 hB).comp (hσ.continuous.comp hpt)
  have hdσ_q : Continuous (fun q : ℝ × ℝ => fderiv ℝ σ (pt2 q.1 q.2)) :=
    (hσ.continuous_fderiv one_ne_zero).comp hpt
  have hv1 : Continuous (fun q : ℝ × ℝ => (fderiv ℝ σ (pt2 q.1 q.2)) e1_2) :=
    hdσ_q.clm_apply continuous_const
  have hv2 : Continuous (fun q : ℝ × ℝ => (fderiv ℝ σ (pt2 q.1 q.2)) e2_2) :=
    hdσ_q.clm_apply continuous_const
  have hcr : Continuous (fun q : ℝ × ℝ =>
      cross3 ((fderiv ℝ σ (pt2 q.1 q.2)) e1_2) ((fderiv ℝ σ (pt2 q.1 q.2)) e2_2)) :=
    continuous_cross3.comp (hv1.prodMk hv2)
  exact Continuous.inner hcurl_q hcr

private lemma continuous_edgeIntegrand {B : Vec3 → Vec3} (hB : ContDiff ℝ 1 B)
    {σ : Vec2 → Vec3} (hσ : ContDiff ℝ 1 σ) {γ : ℝ → Vec2} (hγ : Continuous γ) (e_dir : Vec2) :
    Continuous (fun s : ℝ => ⟪B (σ (γ s)), (fderiv ℝ σ (γ s)) e_dir⟫_ℝ) :=
  Continuous.inner (hB.continuous.comp (hσ.continuous.comp hγ))
    (((hσ.continuous_fderiv one_ne_zero).comp hγ).clm_apply continuous_const)

private lemma ptwise_edge_est {w b d₁ d₀ : Vec3} {M_B M_Dσ η : ℝ}
    (_hMD : 1 ≤ M_Dσ) (hη_nn : 0 ≤ η)
    (hwb : ‖w - b‖ ≤ 2 * η) (hb : ‖b‖ ≤ M_B)
    (hd_diff : ‖d₁ - d₀‖ ≤ η) (hd0 : ‖d₀‖ ≤ M_Dσ) (hd_half : ‖d₁ - d₀‖ ≤ 1 / 2) :
    |⟪w, d₁⟫_ℝ - ⟪b, d₀⟫_ℝ| ≤ (2 * (M_Dσ + 1) + M_B) * η := by
  have hd1 : ‖d₁‖ ≤ M_Dσ + 1 := by
    have htri := norm_le_insert' d₁ d₀
    linarith
  have hsplit : ⟪w, d₁⟫_ℝ - ⟪b, d₀⟫_ℝ = ⟪w - b, d₁⟫_ℝ + ⟪b, d₁ - d₀⟫_ℝ := by
    simp only [inner_sub_left, inner_sub_right]; ring
  rw [hsplit]
  have hcs1 := (abs_real_inner_le_norm (w - b) d₁).trans
    (mul_le_mul hwb hd1 (norm_nonneg _) (by linarith))
  have hcs2 := (abs_real_inner_le_norm b (d₁ - d₀)).trans
    (mul_le_mul hb hd_diff (norm_nonneg _) (le_trans (norm_nonneg b) hb))
  have heq : 2 * η * (M_Dσ + 1) + M_B * η = (2 * (M_Dσ + 1) + M_B) * η := by ring
  exact (abs_add_le _ _).trans (by linarith)

private lemma ptwise_surf_est {c₁ c₀ a₁ b₁ a₀ b₀ : Vec3} {M_DB M_Dσ η : ℝ}
    (hMD : 1 ≤ M_Dσ) (hMDB : 1 ≤ M_DB) (hη_nn : 0 ≤ η)
    (hc_diff : ‖c₁ - c₀‖ ≤ 12 * η) (hc0 : ‖c₀‖ ≤ 6 * M_DB)
    (ha_diff : ‖a₁ - a₀‖ ≤ η) (hb_diff : ‖b₁ - b₀‖ ≤ η)
    (ha0 : ‖a₀‖ ≤ M_Dσ) (hb0 : ‖b₀‖ ≤ M_Dσ)
    (ha_half : ‖a₁ - a₀‖ ≤ 1 / 2) (hb_half : ‖b₁ - b₀‖ ≤ 1 / 2) :
    |⟪c₁, cross3 a₁ b₁⟫_ℝ - ⟪c₀, cross3 a₀ b₀⟫_ℝ| ≤
      (24 * (M_Dσ + 1) ^ 2 + 24 * M_DB * (M_Dσ + 1)) * η := by
  have ha1 : ‖a₁‖ ≤ M_Dσ + 1 := by have h := norm_le_insert' a₁ a₀; linarith
  have hb1 : ‖b₁‖ ≤ M_Dσ + 1 := by have h := norm_le_insert' b₁ b₀; linarith
  have hcr_diff : ‖cross3 a₁ b₁ - cross3 a₀ b₀‖ ≤ 4 * (M_Dσ + 1) * η := by
    have hcr_split : cross3 a₁ b₁ - cross3 a₀ b₀ =
        cross3 (a₁ - a₀) b₁ + cross3 a₀ (b₁ - b₀) := by
      ext i; fin_cases i <;> simp [cross3, crossProduct, toFun3, ofFun3] <;> ring
    rw [hcr_split]
    have hp1 : ‖a₁ - a₀‖ * ‖b₁‖ ≤ η * (M_Dσ + 1) :=
      mul_le_mul ha_diff hb1 (norm_nonneg _) hη_nn
    have hc1 : ‖cross3 (a₁ - a₀) b₁‖ ≤ 2 * (M_Dσ + 1) * η :=
      (norm_cross3_le (a₁ - a₀) b₁).trans (by linarith)
    have hp2 : ‖a₀‖ * ‖b₁ - b₀‖ ≤ (M_Dσ + 1) * η :=
      mul_le_mul (by linarith) hb_diff (norm_nonneg _) (by linarith)
    have hc2 : ‖cross3 a₀ (b₁ - b₀)‖ ≤ 2 * (M_Dσ + 1) * η :=
      (norm_cross3_le a₀ (b₁ - b₀)).trans (by linarith)
    exact (norm_add_le _ _).trans (by linarith)
  have hcr1 : ‖cross3 a₁ b₁‖ ≤ 2 * (M_Dσ + 1) ^ 2 := by
    have hp3 : ‖a₁‖ * ‖b₁‖ ≤ (M_Dσ + 1) * (M_Dσ + 1) :=
      mul_le_mul ha1 hb1 (norm_nonneg _) (by linarith)
    exact (norm_cross3_le a₁ b₁).trans
      (by linarith [show (M_Dσ + 1) * (M_Dσ + 1) = (M_Dσ + 1) ^ 2 by ring])
  have hsplit : ⟪c₁, cross3 a₁ b₁⟫_ℝ - ⟪c₀, cross3 a₀ b₀⟫_ℝ =
      ⟪c₁ - c₀, cross3 a₁ b₁⟫_ℝ + ⟪c₀, cross3 a₁ b₁ - cross3 a₀ b₀⟫_ℝ := by
    simp only [inner_sub_left, inner_sub_right]; ring
  rw [hsplit]
  have hcs1 := (abs_real_inner_le_norm (c₁ - c₀) (cross3 a₁ b₁)).trans
    (mul_le_mul hc_diff hcr1 (norm_nonneg _) (by linarith))
  have hcs2 := (abs_real_inner_le_norm c₀ (cross3 a₁ b₁ - cross3 a₀ b₀)).trans
    (mul_le_mul hc0 hcr_diff (norm_nonneg _) (by linarith))
  exact (abs_add_le _ _).trans (by linarith [show 12 * η * (2 * (M_Dσ + 1) ^ 2) +
    6 * M_DB * (4 * (M_Dσ + 1) * η) = (24 * (M_Dσ + 1) ^ 2 + 24 * M_DB * (M_Dσ + 1)) * η by ring])

private lemma sqBdry_sub_le_of_ptwise {W B : Vec3 → Vec3} (hW : ContDiff ℝ 1 W)
    (hB : ContDiff ℝ 1 B) {σ_m σ : Vec2 → Vec3} (hσ_m : ContDiff ℝ 1 σ_m)
    (hσ : ContDiff ℝ 1 σ) {r ε : ℝ} (hr : 0 ≤ r) (hε : 0 < ε)
    (h_edge_diff : ∀ {u v : ℝ}, u ∈ Icc 0 r → v ∈ Icc 0 r → ∀ e_dir : Vec2, ‖e_dir‖ = 1 →
      |⟪W (σ_m (pt2 u v)), (fderiv ℝ σ_m (pt2 u v)) e_dir⟫_ℝ -
        ⟪B (σ (pt2 u v)), (fderiv ℝ σ (pt2 u v)) e_dir⟫_ℝ| ≤ ε / (8 * (r + 1))) :
    |sqBdry W σ_m r - sqBdry B σ r| ≤ ε / 2 := by
  have hedge_int : ∀ (f₁ f₂ : ℝ → ℝ), Continuous f₁ → Continuous f₂ →
      (∀ s ∈ Icc 0 r, |f₁ s - f₂ s| ≤ ε / (8 * (r + 1))) →
      |(∫ s in (0 : ℝ)..r, f₁ s) - (∫ s in (0 : ℝ)..r, f₂ s)| ≤ ε / 8 := by
    intro f₁ f₂ hc1 hc2 hbnd
    rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable 0 r) (hc2.intervalIntegrable 0 r),
      ← Real.norm_eq_abs]
    have hle : ‖∫ s in (0 : ℝ)..r, (f₁ s - f₂ s)‖ ≤ (ε / (8 * (r + 1))) * |r - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
      rw [uIoc_of_le hr] at hs
      rw [Real.norm_eq_abs]
      exact hbnd s (Ioc_subset_Icc_self hs)
    rw [sub_zero, abs_of_nonneg hr] at hle
    have hlt : (ε / (8 * (r + 1))) * r ≤ (ε / (8 * (r + 1))) * (r + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hcanc : (r + 1) * (ε / (8 * (r + 1))) = ε / 8 :=
      mul_div_cancel_factor (by positivity) (by norm_num) (by ring)
    linarith [show (ε / (8 * (r + 1))) * (r + 1) = (r + 1) * (ε / (8 * (r + 1))) by ring]
  have hpt_u0 : Continuous (fun u : ℝ => pt2 u 0) := (continuous_id.smul continuous_const).add continuous_const
  have hpt_ur : Continuous (fun u : ℝ => pt2 u r) := (continuous_id.smul continuous_const).add continuous_const
  have hpt_rv : Continuous (fun v : ℝ => pt2 r v) := continuous_const.add (continuous_id.smul continuous_const)
  have hpt_0v : Continuous (fun v : ℝ => pt2 0 v) := continuous_const.add (continuous_id.smul continuous_const)
  have he1 := hedge_int _ _ (continuous_edgeIntegrand hW hσ_m hpt_u0 e1_2)
    (continuous_edgeIntegrand hB hσ hpt_u0 e1_2) (fun u hu => h_edge_diff hu ⟨le_rfl, hr⟩ e1_2 norm_e1_2)
  have he2 := hedge_int _ _ (continuous_edgeIntegrand hW hσ_m hpt_rv e2_2)
    (continuous_edgeIntegrand hB hσ hpt_rv e2_2) (fun v hv => h_edge_diff ⟨hr, le_rfl⟩ hv e2_2 norm_e2_2)
  have he3 := hedge_int _ _ (continuous_edgeIntegrand hW hσ_m hpt_ur e1_2)
    (continuous_edgeIntegrand hB hσ hpt_ur e1_2) (fun u hu => h_edge_diff hu ⟨hr, le_rfl⟩ e1_2 norm_e1_2)
  have he4 := hedge_int _ _ (continuous_edgeIntegrand hW hσ_m hpt_0v e2_2)
    (continuous_edgeIntegrand hB hσ hpt_0v e2_2) (fun v hv => h_edge_diff ⟨le_rfl, hr⟩ hv e2_2 norm_e2_2)
  unfold sqBdry
  have hrearr : ∀ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℝ,
      |(a₁ + a₂ - a₃ - a₄) - (b₁ + b₂ - b₃ - b₄)| ≤
        |a₁ - b₁| + |a₂ - b₂| + |a₃ - b₃| + |a₄ - b₄| := by
    intro a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄
    have heq : (a₁ + a₂ - a₃ - a₄) - (b₁ + b₂ - b₃ - b₄) =
        (a₁ - b₁) + (a₂ - b₂) - (a₃ - b₃) - (a₄ - b₄) := by ring
    rw [heq]
    linarith [abs_sub ((a₁ - b₁) + (a₂ - b₂) - (a₃ - b₃)) (a₄ - b₄),
      abs_sub ((a₁ - b₁) + (a₂ - b₂)) (a₃ - b₃),
      abs_add_le (a₁ - b₁) (a₂ - b₂)]
  exact (hrearr _ _ _ _ _ _ _ _).trans (by linarith)

private lemma sqSurf_sub_le_of_ptwise {W B : Vec3 → Vec3} (hW : ContDiff ℝ 1 W)
    (hB : ContDiff ℝ 1 B) {σ_m σ : Vec2 → Vec3} (hσ_m : ContDiff ℝ 1 σ_m)
    (hσ : ContDiff ℝ 1 σ) {r ε : ℝ} (hr : 0 ≤ r) (hε : 0 < ε)
    (h_pt_surf : ∀ u ∈ Icc 0 r, ∀ v ∈ Icc 0 r,
      |⟪curl3 W (σ_m (pt2 u v)),
          cross3 ((fderiv ℝ σ_m (pt2 u v)) e1_2) ((fderiv ℝ σ_m (pt2 u v)) e2_2)⟫_ℝ -
        ⟪curl3 B (σ (pt2 u v)),
          cross3 ((fderiv ℝ σ (pt2 u v)) e1_2) ((fderiv ℝ σ (pt2 u v)) e2_2)⟫_ℝ| ≤
        ε / (2 * (r + 1) ^ 2)) :
    |sqSurf W σ_m r - sqSurf B σ r| ≤ ε / 2 := by
  have h_dbl := abs_double_integral_sub_le hr (by positivity : 0 ≤ ε / (2 * (r + 1) ^ 2))
    (continuous_surfIntegrand hW hσ_m) (continuous_surfIntegrand hB hσ) h_pt_surf
  have hr_sq : r ^ 2 ≤ (r + 1) ^ 2 := sq_le_sq' (by linarith) (by linarith)
  have hm := mul_le_mul_of_nonneg_left hr_sq (by positivity : 0 ≤ ε / (2 * (r + 1) ^ 2))
  have hcanc : (r + 1) ^ 2 * (ε / (2 * (r + 1) ^ 2)) = ε / 2 :=
    mul_div_cancel_factor (by positivity) (by norm_num) (by ring)
  unfold sqSurf
  linarith [show (ε / (2 * (r + 1) ^ 2)) * (r + 1) ^ 2 = (r + 1) ^ 2 * (ε / (2 * (r + 1) ^ 2)) by ring]

/-- `C^1` Stokes theorem on `[0, r]²` via double `C^1` mollification (`SmoothMollifier`). -/
theorem c1_square_stokes {B : Vec3 → Vec3} (hB : ContDiff ℝ 1 B)
    {σ : Vec2 → Vec3} (hσ : ContDiff ℝ 1 σ) {r : ℝ} (hr : 0 ≤ r) :
    sqBdry B σ r = sqSurf B σ r := by
  apply eq_of_abs_sub_le_all
  intro ε hε
  obtain ⟨R₂, hR₂⟩ : ∃ R₂ : ℝ, R₂ = 2 * r + 1 := ⟨_, rfl⟩
  have hR₂_nn : 0 ≤ R₂ := by rw [hR₂]; positivity
  rcases ((isCompact_closedBall (0 : Vec2) R₂).image hσ.continuous.norm).bddAbove with ⟨Mσ₀, hMσ₀⟩
  rcases ((isCompact_closedBall (0 : Vec2) R₂).image
    (hσ.continuous_fderiv one_ne_zero).norm).bddAbove with ⟨MDσ₀, hMDσ₀⟩
  obtain ⟨M_σ, hM_σ⟩ : ∃ M_σ : ℝ, M_σ = max 0 Mσ₀ + 1 := ⟨_, rfl⟩
  obtain ⟨M_Dσ, hM_Dσ⟩ : ∃ M_Dσ : ℝ, M_Dσ = max 1 MDσ₀ + 1 := ⟨_, rfl⟩
  have hMD_pos : 1 ≤ M_Dσ := by rw [hM_Dσ]; linarith [le_max_left (1 : ℝ) MDσ₀]
  have hσ_le : ∀ p ∈ closedBall (0 : Vec2) R₂, ‖σ p‖ ≤ M_σ ∧ ‖fderiv ℝ σ p‖ ≤ M_Dσ := by
    intro p hp
    refine ⟨?_, ?_⟩
    · have hm := hMσ₀ ⟨p, hp, rfl⟩; rw [hM_σ]; linarith [le_max_right (0 : ℝ) Mσ₀]
    · have hm := hMDσ₀ ⟨p, hp, rfl⟩; rw [hM_Dσ]; linarith [le_max_right (1 : ℝ) MDσ₀]
  obtain ⟨R₃, hR₃⟩ : ∃ R₃ : ℝ, R₃ = M_σ + 2 := ⟨_, rfl⟩
  have hR₃_nn : 0 ≤ R₃ := by rw [hR₃, hM_σ]; linarith [le_max_left (0 : ℝ) Mσ₀]
  rcases ((isCompact_closedBall (0 : Vec3) R₃).image hB.continuous.norm).bddAbove with ⟨MB₀, hMB₀⟩
  rcases ((isCompact_closedBall (0 : Vec3) R₃).image
    (hB.continuous_fderiv one_ne_zero).norm).bddAbove with ⟨MDB₀, hMDB₀⟩
  obtain ⟨M_B, hM_B⟩ : ∃ M_B : ℝ, M_B = max 1 MB₀ + 1 := ⟨_, rfl⟩
  obtain ⟨M_DB, hM_DB⟩ : ∃ M_DB : ℝ, M_DB = max 1 MDB₀ + 1 := ⟨_, rfl⟩
  have hMB_pos : 1 ≤ M_B := by rw [hM_B]; linarith [le_max_left (1 : ℝ) MB₀]
  have hMDB_pos : 1 ≤ M_DB := by rw [hM_DB]; linarith [le_max_left (1 : ℝ) MDB₀]
  have hB_le : ∀ y ∈ closedBall (0 : Vec3) R₃, ‖B y‖ ≤ M_B ∧ ‖fderiv ℝ B y‖ ≤ M_DB := by
    intro y hy
    refine ⟨?_, ?_⟩
    · have hm := hMB₀ ⟨y, hy, rfl⟩; rw [hM_B]; linarith [le_max_right (1 : ℝ) MB₀]
    · have hm := hMDB₀ ⟨y, hy, rfl⟩; rw [hM_DB]; linarith [le_max_right (1 : ℝ) MDB₀]
  obtain ⟨K_denom, hK_denom⟩ : ∃ K_denom : ℝ,
      K_denom = 32 * (r + 1) ^ 2 * (M_B + 6 * M_DB + 1) * (M_Dσ + 1) ^ 2 := ⟨_, rfl⟩
  have hK_denom_pos : 0 < K_denom := by rw [hK_denom]; positivity
  obtain ⟨η_target, hη_target⟩ : ∃ η_target : ℝ, η_target = ε / K_denom := ⟨_, rfl⟩
  have hη_pos : 0 < η_target := by rw [hη_target]; exact div_pos hε hK_denom_pos
  have hB_uc : UniformContinuousOn B (closedBall (0 : Vec3) R₃) :=
    (isCompact_closedBall (0 : Vec3) R₃).uniformContinuousOn_of_continuous hB.continuous.continuousOn
  have hDB_uc : UniformContinuousOn (fderiv ℝ B) (closedBall (0 : Vec3) R₃) :=
    (isCompact_closedBall (0 : Vec3) R₃).uniformContinuousOn_of_continuous
      (hB.continuous_fderiv one_ne_zero).continuousOn
  rcases Metric.uniformContinuousOn_iff.mp hB_uc η_target hη_pos with ⟨δ_B1, hδ_B1_pos, hδ_B1⟩
  rcases Metric.uniformContinuousOn_iff.mp hDB_uc η_target hη_pos with ⟨δ_B2, hδ_B2_pos, hδ_B2⟩
  obtain ⟨δ_σ, hδ_σ⟩ : ∃ δ_σ : ℝ,
      δ_σ = min (1 / 2) (min (δ_B1 / 2) (min (δ_B2 / 2) η_target)) := ⟨_, rfl⟩
  have hδ_σ_pos : 0 < δ_σ := by
    rw [hδ_σ]
    exact lt_min (by positivity) (lt_min (half_pos hδ_B1_pos) (lt_min (half_pos hδ_B2_pos) hη_pos))
  have hδ_σ_le12 : δ_σ ≤ 1 / 2 := by rw [hδ_σ]; exact min_le_left _ _
  have hδ_σ_leB1 : δ_σ ≤ δ_B1 / 2 := by rw [hδ_σ]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hδ_σ_leB2 : δ_σ ≤ δ_B2 / 2 := by
    rw [hδ_σ]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_σ_leη : δ_σ ≤ η_target := by
    rw [hδ_σ]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  rcases SmoothMollifier.exists_contDiff_two_c1_approx_on_ball (volume : Measure Vec2)
    hσ hR₂_nn hδ_σ_pos with ⟨σ_m, hσ_m_cd, hσ_m⟩
  rcases SmoothMollifier.exists_contDiff_two_c1_approx_on_ball (volume : Measure Vec3)
    hB hR₃_nn hη_pos with ⟨W_m, hW_m_cd, hW_m⟩
  have hW1 : ContDiff ℝ 1 W_m := hW_m_cd.of_le one_le_two
  have hσm1 : ContDiff ℝ 1 σ_m := hσ_m_cd.of_le one_le_two
  have h_smooth := smooth_square_stokes hW_m_cd hσ_m_cd hr

  have h_pt_common : ∀ {u v : ℝ}, u ∈ Icc 0 r → v ∈ Icc 0 r →
      pt2 u v ∈ closedBall (0 : Vec2) R₂ ∧
      σ (pt2 u v) ∈ closedBall (0 : Vec3) R₃ ∧
      σ_m (pt2 u v) ∈ closedBall (0 : Vec3) R₃ := by
    intro u v hu hv
    have hp_R2 : pt2 u v ∈ closedBall (0 : Vec2) R₂ := by
      rw [mem_closedBall, dist_zero_right, hR₂]; have h1 := norm_pt2_le hu hv; linarith
    have hσ_p := hσ_le (pt2 u v) hp_R2
    have hσm_p := hσ_m (pt2 u v) hp_R2
    have hσ_R3 : σ (pt2 u v) ∈ closedBall (0 : Vec3) R₃ := by
      rw [mem_closedBall, dist_zero_right, hR₃]; linarith [hσ_p.1]
    have hσm_R3 : σ_m (pt2 u v) ∈ closedBall (0 : Vec3) R₃ := by
      rw [mem_closedBall, dist_zero_right, hR₃]
      have htri := norm_le_insert' (σ_m (pt2 u v)) (σ (pt2 u v))
      have hd12 : ‖σ_m (pt2 u v) - σ (pt2 u v)‖ ≤ 1 / 2 := hσm_p.1.trans hδ_σ_le12
      linarith [hσ_p.1]
    exact ⟨hp_R2, hσ_R3, hσm_R3⟩

  have h_bdry_close : |sqBdry W_m σ_m r - sqBdry B σ r| ≤ ε / 2 := by
    refine sqBdry_sub_le_of_ptwise hW1 hB hσm1 hσ hr hε fun {u v} hu hv e_dir he_norm => ?_
    rcases h_pt_common hu hv with ⟨hp_R2, hσ_R3, hσm_R3⟩
    have hσ_p := hσ_le (pt2 u v) hp_R2
    have hσm_p := hσ_m (pt2 u v) hp_R2
    have hWm_y := hW_m (σ_m (pt2 u v)) hσm_R3
    have hB_diff : ‖W_m (σ_m (pt2 u v)) - B (σ (pt2 u v))‖ ≤ 2 * η_target := by
      have hd_lt : dist (σ_m (pt2 u v)) (σ (pt2 u v)) < δ_B1 := by
        rw [dist_eq_norm]; linarith [hσm_p.1.trans hδ_σ_leB1]
      have h_d := hδ_B1 (σ_m (pt2 u v)) hσm_R3 (σ (pt2 u v)) hσ_R3 hd_lt
      rw [dist_eq_norm] at h_d
      have htri : ‖W_m (σ_m (pt2 u v)) - B (σ (pt2 u v))‖ ≤
          ‖W_m (σ_m (pt2 u v)) - B (σ_m (pt2 u v))‖ + ‖B (σ_m (pt2 u v)) - B (σ (pt2 u v))‖ := by
        have heq : W_m (σ_m (pt2 u v)) - B (σ (pt2 u v)) =
            (W_m (σ_m (pt2 u v)) - B (σ_m (pt2 u v))) + (B (σ_m (pt2 u v)) - B (σ (pt2 u v))) := by abel
        rw [heq]; exact norm_add_le _ _
      linarith [hWm_y.1, h_d.le]
    have hD_op : ‖(fderiv ℝ σ_m (pt2 u v)) e_dir - (fderiv ℝ σ (pt2 u v)) e_dir‖ ≤ δ_σ := by
      calc ‖(fderiv ℝ σ_m (pt2 u v) - fderiv ℝ σ (pt2 u v)) e_dir‖ ≤
            ‖fderiv ℝ σ_m (pt2 u v) - fderiv ℝ σ (pt2 u v)‖ * ‖e_dir‖ :=
          ContinuousLinearMap.le_opNorm _ _
        _ ≤ δ_σ := by rw [he_norm, mul_one]; exact hσm_p.2
    have hD0_le : ‖(fderiv ℝ σ (pt2 u v)) e_dir‖ ≤ M_Dσ := by
      calc ‖(fderiv ℝ σ (pt2 u v)) e_dir‖ ≤ ‖fderiv ℝ σ (pt2 u v)‖ * ‖e_dir‖ :=
          ContinuousLinearMap.le_opNorm _ _
        _ ≤ M_Dσ := by rw [he_norm, mul_one]; exact hσ_p.2
    have hpt := ptwise_edge_est hMD_pos hη_pos.le hB_diff (hB_le _ hσ_R3).1
      (hD_op.trans hδ_σ_leη) hD0_le (hD_op.trans hδ_σ_le12)
    have hnum := mul_le_mul_of_nonneg_right (edge_denom_ineq hr hMB_pos hMDB_pos hMD_pos) hη_pos.le
    have hrhs : 4 * (r + 1) * ((M_B + 6 * M_DB + 1) * (M_Dσ + 1) ^ 2) * η_target = ε / (8 * (r + 1)) := by
      rw [hη_target]
      exact mul_div_cancel_factor hK_denom_pos.ne' (by positivity) (by rw [hK_denom]; ring)
    linarith

  have h_surf_close : |sqSurf W_m σ_m r - sqSurf B σ r| ≤ ε / 2 := by
    refine sqSurf_sub_le_of_ptwise hW1 hB hσm1 hσ hr hε fun u hu v hv => ?_
    rcases h_pt_common hu hv with ⟨hp_R2, hσ_R3, hσm_R3⟩
    have hσ_p := hσ_le (pt2 u v) hp_R2
    have hσm_p := hσ_m (pt2 u v) hp_R2
    have hWm_y := hW_m (σ_m (pt2 u v)) hσm_R3
    have h_curl_diff : ‖curl3 W_m (σ_m (pt2 u v)) - curl3 B (σ (pt2 u v))‖ ≤ 12 * η_target := by
      unfold curl3 jac
      have hd_lt : dist (σ_m (pt2 u v)) (σ (pt2 u v)) < δ_B2 := by
        rw [dist_eq_norm]; linarith [hσm_p.1.trans hδ_σ_leB2]
      have h_d := hδ_B2 (σ_m (pt2 u v)) hσm_R3 (σ (pt2 u v)) hσ_R3 hd_lt
      rw [dist_eq_norm] at h_d
      have hDB_tot : ‖fderiv ℝ W_m (σ_m (pt2 u v)) - fderiv ℝ B (σ (pt2 u v))‖ ≤ 2 * η_target := by
        have heq : fderiv ℝ W_m (σ_m (pt2 u v)) - fderiv ℝ B (σ (pt2 u v)) =
            (fderiv ℝ W_m (σ_m (pt2 u v)) - fderiv ℝ B (σ_m (pt2 u v))) +
              (fderiv ℝ B (σ_m (pt2 u v)) - fderiv ℝ B (σ (pt2 u v))) := by abel
        rw [heq]; exact (norm_add_le _ _).trans (by linarith [hWm_y.2, h_d.le])
      exact (norm_curl3_sub_le _ _).trans (by linarith)
    have h_curlB_le : ‖curl3 B (σ (pt2 u v))‖ ≤ 6 * M_DB := by
      have h0 : axialVec (fderivToMat3 (0 : Vec3 →L[ℝ] Vec3)) = 0 := by
        ext i; fin_cases i <;> simp [axialVec, fderivToMat3]
      unfold curl3 jac
      rw [← sub_zero (axialVec (fderivToMat3 (fderiv ℝ B (σ (pt2 u v))))), ← h0]
      have hm := mul_le_mul_of_nonneg_left (hB_le _ hσ_R3).2 (by norm_num : (0 : ℝ) ≤ 6)
      have hnorm := norm_curl3_sub_le (fderiv ℝ B (σ (pt2 u v))) 0
      rw [sub_zero] at hnorm
      exact hnorm.trans hm
    have ha_op : ‖(fderiv ℝ σ_m (pt2 u v)) e1_2 - (fderiv ℝ σ (pt2 u v)) e1_2‖ ≤ δ_σ := by
      calc ‖(fderiv ℝ σ_m (pt2 u v) - fderiv ℝ σ (pt2 u v)) e1_2‖ ≤
            ‖fderiv ℝ σ_m (pt2 u v) - fderiv ℝ σ (pt2 u v)‖ * ‖e1_2‖ :=
          ContinuousLinearMap.le_opNorm _ _
        _ ≤ δ_σ := by rw [norm_e1_2, mul_one]; exact hσm_p.2
    have hb_op : ‖(fderiv ℝ σ_m (pt2 u v)) e2_2 - (fderiv ℝ σ (pt2 u v)) e2_2‖ ≤ δ_σ := by
      calc ‖(fderiv ℝ σ_m (pt2 u v) - fderiv ℝ σ (pt2 u v)) e2_2‖ ≤
            ‖fderiv ℝ σ_m (pt2 u v) - fderiv ℝ σ (pt2 u v)‖ * ‖e2_2‖ :=
          ContinuousLinearMap.le_opNorm _ _
        _ ≤ δ_σ := by rw [norm_e2_2, mul_one]; exact hσm_p.2
    have ha0 : ‖(fderiv ℝ σ (pt2 u v)) e1_2‖ ≤ M_Dσ := by
      calc ‖(fderiv ℝ σ (pt2 u v)) e1_2‖ ≤ ‖fderiv ℝ σ (pt2 u v)‖ * ‖e1_2‖ :=
          ContinuousLinearMap.le_opNorm _ _
        _ ≤ M_Dσ := by rw [norm_e1_2, mul_one]; exact hσ_p.2
    have hb0 : ‖(fderiv ℝ σ (pt2 u v)) e2_2‖ ≤ M_Dσ := by
      calc ‖(fderiv ℝ σ (pt2 u v)) e2_2‖ ≤ ‖fderiv ℝ σ (pt2 u v)‖ * ‖e2_2‖ :=
          ContinuousLinearMap.le_opNorm _ _
        _ ≤ M_Dσ := by rw [norm_e2_2, mul_one]; exact hσ_p.2
    have hpt := ptwise_surf_est hMD_pos hMDB_pos hη_pos.le h_curl_diff h_curlB_le
      (ha_op.trans hδ_σ_leη) (hb_op.trans hδ_σ_leη) ha0 hb0
      (ha_op.trans hδ_σ_le12) (hb_op.trans hδ_σ_le12)
    have hnum := mul_le_mul_of_nonneg_right (surf_denom_ineq hMB_pos hMDB_pos hMD_pos) hη_pos.le
    have hrhs : 16 * (M_B + 6 * M_DB + 1) * (M_Dσ + 1) ^ 2 * η_target = ε / (2 * (r + 1) ^ 2) := by
      rw [hη_target]
      exact mul_div_cancel_factor hK_denom_pos.ne' (by positivity) (by rw [hK_denom]; ring)
    linarith

  rw [← h_smooth] at h_surf_close
  have htri : |sqBdry B σ r - sqSurf B σ r| ≤
      |sqBdry W_m σ_m r - sqBdry B σ r| + |sqBdry W_m σ_m r - sqSurf B σ r| := by
    rw [abs_sub_comm (sqBdry W_m σ_m r) (sqBdry B σ r)]
    exact abs_sub_le _ _ _
  linarith

/-- Average over `[0, r]²` tends to `g(0, 0)` as `r → 0⁺` for continuous `g`. -/
theorem tendsto_div_sq_double_integral {g : ℝ → ℝ → ℝ}
    (hg : Continuous (Function.uncurry g)) :
    Tendsto (fun r : ℝ => (r ^ 2)⁻¹ * ∫ u in (0 : ℝ)..r, ∫ v in (0 : ℝ)..r, g u v)
      (𝓝[>] 0) (𝓝 (g 0 0)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  rcases Metric.continuousAt_iff.mp (hg.continuousAt (x := (0, 0))) (ε / 2) (half_pos hε) with
    ⟨δ, hδ_pos, hδ⟩
  refine ⟨δ, hδ_pos, fun r hr_pos hr_dist => ?_⟩
  rw [mem_Ioi] at hr_pos
  rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos] at hr_dist
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr_pos
  have hconst_int : (r ^ 2)⁻¹ * (∫ _u in (0 : ℝ)..r, ∫ _v in (0 : ℝ)..r, g 0 0) = g 0 0 := by
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp [hr_pos.ne']
  rw [Real.dist_eq, ← hconst_int, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hr2_pos)]
  have hdbl := abs_double_integral_sub_le hr_pos.le (half_pos hε).le hg continuous_const
    fun u hu v hv => by
      have hd := hδ (x := (u, v)) (by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
          abs_of_nonneg hu.1, abs_of_nonneg hv.1]
        exact max_lt (lt_of_le_of_lt hu.2 hr_dist) (lt_of_le_of_lt hv.2 hr_dist))
      rw [Real.dist_eq] at hd
      exact hd.le
  have hm := mul_le_mul_of_nonneg_left hdbl (inv_pos.mpr hr2_pos).le
  have hcanc : (r ^ 2)⁻¹ * (ε / 2 * r ^ 2) = ε / 2 := by
    field_simp [hr2_pos.ne']
  rw [hcanc] at hm
  exact lt_of_le_of_lt hm (half_lt_self hε)

end SquareStokes
end
