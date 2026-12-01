import C1EulerLiouville.Defs
import C1EulerLiouville.BridgeLemmas
import C1EulerLiouville.JacobiFormula
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

open scoped InnerProductSpace Matrix Convolution Topology
open Filter Metric Set MeasureTheory

noncomputable section

namespace SmoothMollifier

private def cutoffFn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x₀ : E) (R : ℝ) (f : E → Vec3) (y : E) : Vec3 :=
  Real.smoothTransition ((R + 2) ^ 2 - ‖y - x₀‖ ^ 2) • f y

private lemma smoothCutoff_contDiff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x₀ : E) (R : ℝ) {f : E → Vec3} (hf : ContDiff ℝ 1 f) :
    ContDiff ℝ 1 (cutoffFn x₀ R f) := by
  unfold cutoffFn
  have htr : ContDiff ℝ 1 (fun y : E => Real.smoothTransition ((R + 2) ^ 2 - ‖y - x₀‖ ^ 2)) :=
    Real.smoothTransition.contDiff.comp
      (contDiff_const.sub ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)))
  exact htr.smul hf

private lemma smoothCutoff_hasCompactSupport {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (x₀ : E) {R : ℝ} (hR : 0 ≤ R) (f : E → Vec3) :
    HasCompactSupport (cutoffFn x₀ R f) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ (R + 2))
    (Function.support_subset_iff'.mpr fun y hy => ?_)
  rw [mem_closedBall, dist_eq_norm] at hy
  have hgt : R + 2 < ‖y - x₀‖ := lt_of_not_ge hy
  have hsq : (R + 2) ^ 2 ≤ ‖y - x₀‖ ^ 2 := sq_le_sq' (by linarith) hgt.le
  have hz : Real.smoothTransition ((R + 2) ^ 2 - ‖y - x₀‖ ^ 2) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  simp [cutoffFn, hz]

private lemma smoothCutoff_eq_on_ball {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x₀ : E) {R : ℝ} (hR : 0 ≤ R) (f : E → Vec3) {y : E} (hy : y ∈ ball x₀ (R + 1)) :
    cutoffFn x₀ R f y = f y ∧ fderiv ℝ (cutoffFn x₀ R f) y = fderiv ℝ f y := by
  have hev : cutoffFn x₀ R f =ᶠ[𝓝 y] f := by
    filter_upwards [isOpen_ball.mem_nhds hy] with z hz
    rw [mem_ball, dist_eq_norm] at hz
    have hsq : ‖z - x₀‖ ^ 2 ≤ (R + 1) ^ 2 := sq_le_sq' (by linarith [norm_nonneg (z - x₀)]) hz.le
    have hone : Real.smoothTransition ((R + 2) ^ 2 - ‖z - x₀‖ ^ 2) = 1 :=
      Real.smoothTransition.one_of_one_le (by nlinarith)
    simp [cutoffFn, hone]
  exact ⟨hev.eq_of_nhds, hev.fderiv_eq⟩

private lemma precompR_lsmul_eq (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).precompR E =
      (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] (E →L[ℝ] F) →L[ℝ] (E →L[ℝ] F)) := by
  ext c L
  rfl

/-- Uniform `C^1` approximation on `closedBall 0 R` by a `C^2` map via normed bump convolution. -/
theorem exists_contDiff_two_c1_approx_on_ball {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : E → Vec3} (hf : ContDiff ℝ 1 f) {R : ℝ} (hR : 0 ≤ R) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : E → Vec3, ContDiff ℝ 2 g ∧
      ∀ x ∈ closedBall (0 : E) R, ‖g x - f x‖ ≤ δ ∧ ‖fderiv ℝ g x - fderiv ℝ f x‖ ≤ δ := by
  set fc : E → Vec3 := cutoffFn 0 R f
  have hfc_cd : ContDiff ℝ 1 fc := smoothCutoff_contDiff 0 R hf
  have hfc_supp : HasCompactSupport fc := smoothCutoff_hasCompactSupport 0 hR f
  have hfc_loc : LocallyIntegrable fc μ := hfc_cd.continuous.locallyIntegrable
  have hf_uc : UniformContinuousOn f (closedBall (0 : E) (R + 1)) :=
    (isCompact_closedBall (0 : E) (R + 1)).uniformContinuousOn_of_continuous hf.continuous.continuousOn
  have hdf_uc : UniformContinuousOn (fderiv ℝ f) (closedBall (0 : E) (R + 1)) :=
    (isCompact_closedBall (0 : E) (R + 1)).uniformContinuousOn_of_continuous
      (hf.continuous_fderiv one_ne_zero).continuousOn
  rcases Metric.uniformContinuousOn_iff.mp hf_uc δ hδ with ⟨η₁, hη₁_pos, hη₁⟩
  rcases Metric.uniformContinuousOn_iff.mp hdf_uc δ hδ with ⟨η₂, hη₂_pos, hη₂⟩
  set rOut : ℝ := min (1 / 2) (min η₁ η₂)
  have hrOut_pos : 0 < rOut := lt_min (by positivity) (lt_min hη₁_pos hη₂_pos)
  set φ : ContDiffBump (0 : E) := ⟨rOut / 2, rOut, half_pos hrOut_pos, half_lt_self hrOut_pos⟩
  set g : E → Vec3 := φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] fc
  have hg_cd : ContDiff ℝ 2 g :=
    φ.hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      φ.contDiff_normed hfc_loc
  refine ⟨g, hg_cd, fun x hx => ?_⟩
  rw [mem_closedBall, dist_zero_right] at hx
  have hx_in_R1 : x ∈ ball (0 : E) (R + 1) := by rw [mem_ball, dist_zero_right]; linarith
  have hfc_x := smoothCutoff_eq_on_ball 0 hR f hx_in_R1
  have hval : ‖g x - f x‖ ≤ δ := by
    rw [← dist_eq_norm, ← hfc_x.1]
    refine φ.dist_normed_convolution_le hfc_cd.continuous.aestronglyMeasurable fun z hz => ?_
    have hz_rOut : dist z x < rOut := hz
    have hz_lt_12 : dist z x < 1 / 2 := lt_of_lt_of_le hz_rOut (min_le_left _ _)
    have hz_ball : z ∈ ball (0 : E) (R + 1) := by
      rw [mem_ball, dist_zero_right]
      have htri := norm_le_insert' z x
      rw [dist_eq_norm] at hz_lt_12
      linarith
    have hfc_z := smoothCutoff_eq_on_ball 0 hR f hz_ball
    change dist (cutoffFn 0 R f z) (cutoffFn 0 R f x) ≤ δ
    rw [hfc_z.1, hfc_x.1]
    exact (hη₁ z (ball_subset_closedBall hz_ball) x (ball_subset_closedBall hx_in_R1)
      (lt_of_lt_of_le hz_rOut ((min_le_right _ _).trans (min_le_left _ _)))).le
  have hfderiv_g : fderiv ℝ g x =
      (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] fderiv ℝ fc) x := by
    have hfd := hfc_supp.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
      (φ.integrable_normed (μ := μ)).locallyIntegrable hfc_cd x
    rw [precompR_lsmul_eq E Vec3] at hfd
    exact hfd.fderiv
  have hder : ‖fderiv ℝ g x - fderiv ℝ f x‖ ≤ δ := by
    rw [hfderiv_g, ← dist_eq_norm, ← hfc_x.2]
    refine φ.dist_normed_convolution_le
      (hfc_cd.continuous_fderiv one_ne_zero).aestronglyMeasurable fun z hz => ?_
    have hz_rOut : dist z x < rOut := hz
    have hz_lt_12 : dist z x < 1 / 2 := lt_of_lt_of_le hz_rOut (min_le_left _ _)
    have hz_ball : z ∈ ball (0 : E) (R + 1) := by
      rw [mem_ball, dist_zero_right]
      have htri := norm_le_insert' z x
      rw [dist_eq_norm] at hz_lt_12
      linarith
    have hfc_z := smoothCutoff_eq_on_ball 0 hR f hz_ball
    change dist (fderiv ℝ (cutoffFn 0 R f) z) (fderiv ℝ (cutoffFn 0 R f) x) ≤ δ
    rw [hfc_z.2, hfc_x.2]
    exact (hη₂ z (ball_subset_closedBall hz_ball) x (ball_subset_closedBall hx_in_R1)
      (lt_of_lt_of_le hz_rOut ((min_le_right _ _).trans (min_le_right _ _)))).le
  exact ⟨hval, hder⟩

private def entryCLM (i j : Fin 3) : (Vec3 →L[ℝ] Vec3) →L[ℝ] ℝ :=
  (InnerProductSpace.toDual ℝ Vec3 (basisVec i)).comp
    (ContinuousLinearMap.apply ℝ Vec3 (basisVec j))

private lemma entryCLM_apply (i j : Fin 3) (L : Vec3 →L[ℝ] Vec3) :
    entryCLM i j L = fderivToMat3 L i j :=
  (JacobiFormula.fderivToMat3_apply L i j).symm

private def traceCLM : (Vec3 →L[ℝ] Vec3) →L[ℝ] ℝ :=
  entryCLM 0 0 + entryCLM 1 1 + entryCLM 2 2

private lemma traceCLM_apply (L : Vec3 →L[ℝ] Vec3) :
    traceCLM L = Matrix.trace (fderivToMat3 L) := by
  unfold traceCLM
  simp only [add_apply, entryCLM_apply, Matrix.trace, Matrix.diag, Fin.sum_univ_three]

/-- Inward `C^n` harmonic/irrotational-solenoidal mollifier on `closedBall x₀ (R - ε)`. -/
theorem exists_contDiff_nat_div_curl_zero_on_ball (n : ℕ)
    {V : Vec3 → Vec3} (hV : ContDiff ℝ 1 V)
    (hdiv : ∀ y, div3 V y = 0) (hcurl : ∀ y, curl3 V y = 0)
    (x₀ : Vec3) {R M ε δ : ℝ} (hR : 0 < R) (hε_pos : 0 < ε) (_hε_lt : ε < R / 2)
    (hδ : 0 < δ) (hM : ∀ y ∈ closedBall x₀ R, ‖V y‖ ≤ M) :
    ∃ W : Vec3 → Vec3, ContDiff ℝ n W ∧
      (∀ y ∈ closedBall x₀ (R - ε), ‖W y‖ ≤ M) ∧
      (∀ y ∈ ball x₀ (R - ε), div3 W y = 0 ∧ curl3 W y = 0) ∧
      ‖fderiv ℝ W x₀ - fderiv ℝ V x₀‖ ≤ δ := by
  set Vc : Vec3 → Vec3 := cutoffFn x₀ R V
  have hVc_cd : ContDiff ℝ 1 Vc := smoothCutoff_contDiff x₀ R hV
  have hVc_supp : HasCompactSupport Vc := smoothCutoff_hasCompactSupport x₀ hR.le V
  have hVc_loc : LocallyIntegrable Vc volume := hVc_cd.continuous.locallyIntegrable
  have hdV_cont : ContinuousAt (fderiv ℝ V) x₀ := (hV.continuous_fderiv one_ne_zero).continuousAt
  rcases Metric.continuousAt_iff.mp hdV_cont δ hδ with ⟨η, hη_pos, hη⟩
  set rOut : ℝ := min (ε / 2) η
  have hrOut_pos : 0 < rOut := lt_min (half_pos hε_pos) hη_pos
  set φ : ContDiffBump (0 : Vec3) := ⟨rOut / 2, rOut, half_pos hrOut_pos, half_lt_self hrOut_pos⟩
  set W : Vec3 → Vec3 := φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Vc
  have hW_cd : ContDiff ℝ n W :=
    φ.hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      φ.contDiff_normed hVc_loc
  have hfderiv_W : ∀ y : Vec3, fderiv ℝ W y =
      (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fderiv ℝ Vc) y := by
    intro y
    have hfd := hVc_supp.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
      (φ.integrable_normed (μ := volume)).locallyIntegrable hVc_cd y
    rw [precompR_lsmul_eq Vec3 Vec3] at hfd
    exact hfd.fderiv
  refine ⟨W, hW_cd, ?_, ?_, ?_⟩
  · intro y hy
    change ‖∫ t : Vec3, φ.normed volume t • Vc (y - t)‖ ≤ M
    have hint_norm : Integrable (fun t : Vec3 => φ.normed volume t * M) volume :=
      φ.integrable_normed.mul_const M
    have hle_int : ‖∫ t : Vec3, φ.normed volume t • Vc (y - t)‖ ≤
        ∫ t : Vec3, φ.normed volume t * M := by
      refine norm_integral_le_of_norm_le hint_norm (Eventually.of_forall fun t => ?_)
      by_cases ht : t ∈ Function.support (φ.normed volume)
      · rw [φ.support_normed_eq, mem_ball, dist_zero_right] at ht
        have hy_cl : dist y x₀ ≤ R - ε := hy
        have hyt_ball : y - t ∈ closedBall x₀ R := by
          rw [mem_closedBall, dist_eq_norm]
          have htri : ‖(y - t) - x₀‖ ≤ ‖y - x₀‖ + ‖t‖ := by
            have heq : (y - t) - x₀ = (y - x₀) - t := by abel
            rw [heq]
            exact norm_sub_le _ _
          rw [dist_eq_norm] at hy_cl
          have ht_eps : ‖t‖ < ε / 2 := lt_of_lt_of_le ht (min_le_left _ _)
          linarith
        have hyt_R1 : y - t ∈ ball x₀ (R + 1) := by
          rw [mem_ball]
          exact lt_of_le_of_lt hyt_ball (by linarith)
        have hVc_eq : Vc (y - t) = V (y - t) := (smoothCutoff_eq_on_ball x₀ hR.le V hyt_R1).1
        rw [hVc_eq, norm_smul, Real.norm_of_nonneg (φ.nonneg_normed t)]
        exact mul_le_mul_of_nonneg_left (hM (y - t) hyt_ball) (φ.nonneg_normed t)
      · have hz : φ.normed volume t = 0 := Function.notMem_support.mp ht
        simp [hz]
    rw [integral_mul_const, φ.integral_normed, one_mul] at hle_int
    exact hle_int
  · intro y hy
    have hint_conv : Integrable (fun t : Vec3 => φ.normed volume t • fderiv ℝ Vc (y - t)) volume :=
      φ.hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
        (φ.contDiff_normed (μ := volume) (n := 1)).continuous
        (hVc_cd.continuous_fderiv one_ne_zero).locallyIntegrable y
    have h_entry_skew : ∀ (i j : Fin 3),
        fderivToMat3 (fderiv ℝ W y) i j - fderivToMat3 (fderiv ℝ W y) j i = 0 := by
      intro i j
      set L_ij := entryCLM i j - entryCLM j i
      have happ : L_ij (fderiv ℝ W y) =
          fderivToMat3 (fderiv ℝ W y) i j - fderivToMat3 (fderiv ℝ W y) j i := by
        simp [L_ij, sub_apply, entryCLM_apply]
      rw [← happ, hfderiv_W y]
      change L_ij (∫ t : Vec3, φ.normed volume t • fderiv ℝ Vc (y - t)) = 0
      rw [← L_ij.integral_comp_comm hint_conv]
      have hzero_fn : (fun t : Vec3 => L_ij (φ.normed volume t • fderiv ℝ Vc (y - t))) = fun _ => 0 := by
        ext t
        by_cases ht : t ∈ Function.support (φ.normed volume)
        · rw [φ.support_normed_eq, mem_ball, dist_zero_right] at ht
          have hyt_R1 : y - t ∈ ball x₀ (R + 1) := by
            rw [mem_ball, dist_eq_norm] at hy ⊢
            have heq : (y - t) - x₀ = (y - x₀) - t := by abel
            rw [heq]
            have htri := norm_sub_le (y - x₀) t
            have ht_eps : ‖t‖ < ε / 2 := lt_of_lt_of_le ht (min_le_left _ _)
            linarith
          have hdf_eq : fderiv ℝ Vc (y - t) = fderiv ℝ V (y - t) :=
            (smoothCutoff_eq_on_ball x₀ hR.le V hyt_R1).2
          rw [map_smul, hdf_eq]
          have hc_zero := hcurl (y - t)
          have hsym := (axialVec_eq_zero_iff_symmetric (jac V (y - t))).mp hc_zero
          have h_ij := congrFun (congrFun hsym i) j
          simp only [L_ij, sub_apply, entryCLM_apply]
          unfold jac at h_ij
          rw [Matrix.transpose_apply] at h_ij
          simp [h_ij]
        · have hz : φ.normed volume t = 0 := Function.notMem_support.mp ht
          simp [hz]
      rw [hzero_fn, integral_zero]
    have hdiv_zero : div3 W y = 0 := by
      unfold div3 jac
      rw [← traceCLM_apply, hfderiv_W y]
      change traceCLM (∫ t : Vec3, φ.normed volume t • fderiv ℝ Vc (y - t)) = 0
      rw [← traceCLM.integral_comp_comm hint_conv]
      have hzero_fn : (fun t : Vec3 => traceCLM (φ.normed volume t • fderiv ℝ Vc (y - t))) = fun _ => 0 := by
        ext t
        by_cases ht : t ∈ Function.support (φ.normed volume)
        · rw [φ.support_normed_eq, mem_ball, dist_zero_right] at ht
          have hyt_R1 : y - t ∈ ball x₀ (R + 1) := by
            rw [mem_ball, dist_eq_norm] at hy ⊢
            have heq : (y - t) - x₀ = (y - x₀) - t := by abel
            rw [heq]
            have htri := norm_sub_le (y - x₀) t
            have ht_eps : ‖t‖ < ε / 2 := lt_of_lt_of_le ht (min_le_left _ _)
            linarith
          have hdf_eq : fderiv ℝ Vc (y - t) = fderiv ℝ V (y - t) :=
            (smoothCutoff_eq_on_ball x₀ hR.le V hyt_R1).2
          rw [map_smul, hdf_eq, traceCLM_apply]
          change φ.normed volume t • div3 V (y - t) = 0
          rw [hdiv (y - t), smul_zero]
        · have hz : φ.normed volume t = 0 := Function.notMem_support.mp ht
          simp [hz]
      rw [hzero_fn, integral_zero]
    have hcurl_zero : curl3 W y = 0 := by
      unfold curl3 jac
      rw [axialVec_eq_zero_iff_symmetric]
      ext i j
      rw [Matrix.transpose_apply]
      linarith [h_entry_skew i j]
    exact ⟨hdiv_zero, hcurl_zero⟩
  · have hx0_R1 : x₀ ∈ ball x₀ (R + 1) := mem_ball_self (by positivity)
    have hVc_x0 := smoothCutoff_eq_on_ball x₀ hR.le V hx0_R1
    rw [hfderiv_W x₀, ← dist_eq_norm, ← hVc_x0.2]
    refine φ.dist_normed_convolution_le
      (hVc_cd.continuous_fderiv one_ne_zero).aestronglyMeasurable fun z hz => ?_
    have hz_rOut : dist z x₀ < rOut := hz
    have hz_ball : z ∈ ball x₀ (R + 1) := by
      rw [mem_ball]
      have hlt : dist z x₀ < ε / 2 := lt_of_lt_of_le hz_rOut (min_le_left _ _)
      linarith
    have hVc_z := smoothCutoff_eq_on_ball x₀ hR.le V hz_ball
    change dist (fderiv ℝ Vc z) (fderiv ℝ Vc x₀) ≤ δ
    rw [hVc_z.2, hVc_x0.2]
    exact (hη (lt_of_lt_of_le hz_rOut (min_le_right _ _))).le

end SmoothMollifier
end
