import C1EulerLiouville.Defs
import C1EulerLiouville.KelvinCirculation
import C1EulerLiouville.SquareStokes
import Mathlib.Analysis.Calculus.MeanValue

open scoped InnerProductSpace Matrix Topology Interval
open Filter Metric Set MeasureTheory

noncomputable section

namespace HarmonicMeanValue

abbrev P3 := (ℝ × ℝ) × ℝ

abbrev μ2 : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod volume
abbrev μ3 : Measure P3 := μ2.prod volume

def emb3 (p : P3) : Vec3 :=
  p.1.1 • basisVec 0 + p.1.2 • basisVec 1 + p.2 • basisVec 2

theorem continuous_emb3 : Continuous emb3 := by
  unfold emb3
  exact (((continuous_fst.comp continuous_fst).smul continuous_const).add
    ((continuous_snd.comp continuous_fst).smul continuous_const)).add
    (continuous_snd.smul continuous_const)

theorem hasDerivAt_emb3_last (q : ℝ × ℝ) (s : ℝ) :
    HasDerivAt (fun t : ℝ => emb3 (q, t)) (basisVec 2) s := by
  unfold emb3
  exact ((hasDerivAt_const s (q.1 • basisVec 0 + q.2 • basisVec 1)).add
    ((hasDerivAt_id s).smul_const (basisVec 2))).congr_deriv (by simp)

theorem norm_emb3_sq (p : P3) :
    ‖emb3 p‖ ^ 2 = p.1.1 ^ 2 + p.1.2 ^ 2 + p.2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have h0 : (emb3 p).ofLp 0 = p.1.1 := by simp [emb3, basisVec, stdBasis]
  have h1 : (emb3 p).ofLp 1 = p.1.2 := by simp [emb3, basisVec, stdBasis]
  have h2 : (emb3 p).ofLp 2 = p.2 := by simp [emb3, basisVec, stdBasis]
  rw [h0, h1, h2]

def D2 : Set (ℝ × ℝ) := {q | q.1 ^ 2 + q.2 ^ 2 < 1}
def B3 : Set P3 := {p | p.1.1 ^ 2 + p.1.2 ^ 2 + p.2 ^ 2 < 1}

theorem isOpen_D2 : IsOpen D2 :=
  isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const

theorem isOpen_B3 : IsOpen B3 :=
  isOpen_lt ((((continuous_fst.comp continuous_fst).pow 2).add
    ((continuous_snd.comp continuous_fst).pow 2)).add (continuous_snd.pow 2)) continuous_const

theorem emb3_mem_ball_of_mem_B3 {p : P3} (hp : p ∈ B3) : emb3 p ∈ ball (0 : Vec3) 1 := by
  rw [mem_ball, dist_zero_right]
  have h : p.1.1 ^ 2 + p.1.2 ^ 2 + p.2 ^ 2 < 1 := hp
  have hsq : ‖emb3 p‖ ^ 2 < 1 ^ 2 := by rw [norm_emb3_sq]; linarith
  nlinarith [norm_nonneg (emb3 p)]

theorem emb3_mem_closedBall_of_mem_B3 {p : P3} (hp : p ∈ B3) :
    emb3 p ∈ closedBall (0 : Vec3) 1 :=
  ball_subset_closedBall (emb3_mem_ball_of_mem_B3 hp)

private lemma D2_subset_box : D2 ⊆ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
  intro q hq
  have h : q.1 ^ 2 + q.2 ^ 2 < 1 := hq
  refine ⟨⟨by nlinarith [sq_nonneg q.2], by nlinarith [sq_nonneg q.2]⟩,
    ⟨by nlinarith [sq_nonneg q.1], by nlinarith [sq_nonneg q.1]⟩⟩

private lemma B3_subset_box : B3 ⊆ (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ×ˢ Icc (-1 : ℝ) 1 := by
  intro p hp
  have h : p.1.1 ^ 2 + p.1.2 ^ 2 + p.2 ^ 2 < 1 := hp
  refine ⟨⟨⟨by nlinarith [sq_nonneg p.1.2, sq_nonneg p.2],
      by nlinarith [sq_nonneg p.1.2, sq_nonneg p.2]⟩,
    ⟨by nlinarith [sq_nonneg p.1.1, sq_nonneg p.2],
      by nlinarith [sq_nonneg p.1.1, sq_nonneg p.2]⟩⟩,
    ⟨by nlinarith [sq_nonneg p.1.1, sq_nonneg p.1.2],
      by nlinarith [sq_nonneg p.1.1, sq_nonneg p.1.2]⟩⟩

theorem measure_D2_lt_top : μ2 D2 < ⊤ :=
  lt_of_le_of_lt (measure_mono D2_subset_box) (isCompact_Icc.prod isCompact_Icc).measure_lt_top

theorem measure_B3_lt_top : μ3 B3 < ⊤ :=
  lt_of_le_of_lt (measure_mono B3_subset_box)
    ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).measure_lt_top

instance : Fact (μ2 D2 < ⊤) := ⟨measure_D2_lt_top⟩
instance : Fact (μ3 B3 < ⊤) := ⟨measure_B3_lt_top⟩

theorem integrableOn_D2_of_continuous {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn f D2 μ2 :=
  (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set D2_subset_box

theorem integrableOn_B3_of_continuous {F : P3 → ℝ} (hF : Continuous F) :
    IntegrableOn F B3 μ3 :=
  (hF.continuousOn.integrableOn_compact
    ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc)).mono_set B3_subset_box

def chordR (q : ℝ × ℝ) : ℝ := Real.sqrt (1 - q.1 ^ 2 - q.2 ^ 2)
def chordR1 (s : ℝ) : ℝ := Real.sqrt (1 - s ^ 2)

/-- Fubini chord decomposition on `B3`: slice over `q ∈ D2` and `s ∈ [-chordR q, chordR q]`. -/
theorem setIntegral_B3_eq_D2_chord {F : P3 → ℝ} (hF : Continuous F) :
    (∫ p in B3, F p ∂μ3) =
      ∫ q in D2, (∫ s in (-chordR q)..(chordR q), F (q, s)) ∂μ2 := by
  have hint_ind : Integrable (B3.indicator F) μ3 :=
    (integrable_indicator_iff isOpen_B3.measurableSet).mpr (integrableOn_B3_of_continuous hF)
  rw [← integral_indicator isOpen_B3.measurableSet, integral_prod _ hint_ind,
    ← integral_indicator isOpen_D2.measurableSet]
  refine congrArg (fun g : ℝ × ℝ → ℝ => ∫ q, g q ∂μ2) (funext fun q => ?_)
  by_cases hq : q ∈ D2
  · have hpos : 0 < 1 - q.1 ^ 2 - q.2 ^ 2 := by
      have h : q.1 ^ 2 + q.2 ^ 2 < 1 := hq; linarith
    have hL_pos : 0 < chordR q := Real.sqrt_pos.mpr hpos
    have hL_sq : chordR q ^ 2 = 1 - q.1 ^ 2 - q.2 ^ 2 := Real.sq_sqrt hpos.le
    have hiff : ∀ s : ℝ, (q, s) ∈ B3 ↔ s ∈ Ioo (-chordR q) (chordR q) := by
      intro s
      change (q.1 ^ 2 + q.2 ^ 2 + s ^ 2 < 1) ↔ (-chordR q < s ∧ s < chordR q)
      constructor
      · intro hs
        have hsq : s ^ 2 < chordR q ^ 2 := by linarith
        exact abs_lt.mp (by
          rw [← Real.sqrt_sq_eq_abs]
          exact (Real.sqrt_lt_sqrt (sq_nonneg s) hsq).trans_eq (Real.sqrt_sq hL_pos.le))
      · intro ⟨h1, h2⟩
        have hsq : s ^ 2 < chordR q ^ 2 := sq_lt_sq' h1 h2
        linarith
    have hind_eq : (fun s : ℝ => B3.indicator F (q, s)) =
        (Ioo (-chordR q) (chordR q)).indicator (fun s => F (q, s)) := by
      ext s
      by_cases hs : (q, s) ∈ B3
      · simp [hs, (hiff s).mp hs]
      · simp [hs, mt (hiff s).mpr hs]
    rw [hind_eq, integral_indicator isOpen_Ioo.measurableSet,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith),
      indicator_of_mem hq]
  · have hemp : ∀ s : ℝ, (q, s) ∉ B3 := by
      intro s hs
      apply hq
      have h : q.1 ^ 2 + q.2 ^ 2 + s ^ 2 < 1 := hs
      show q.1 ^ 2 + q.2 ^ 2 < 1
      nlinarith [sq_nonneg s]
    simp [hemp, hq]

/-- Fubini chord decomposition on `D2`: slice over `s₁ ∈ [-1, 1]` and `s₂ ∈ [-chordR1 s₁, chordR1 s₁]`. -/
theorem setIntegral_D2_eq_chord {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    (∫ q in D2, f q ∂μ2) =
      ∫ s₁ in (-1 : ℝ)..1, ∫ s₂ in (-chordR1 s₁)..(chordR1 s₁), f (s₁, s₂) := by
  have hint_ind : Integrable (D2.indicator f) μ2 :=
    (integrable_indicator_iff isOpen_D2.measurableSet).mpr (integrableOn_D2_of_continuous hf)
  rw [← integral_indicator isOpen_D2.measurableSet, integral_prod _ hint_ind,
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    integral_Ioc_eq_integral_Ioo, ← integral_indicator isOpen_Ioo.measurableSet]
  refine congrArg (fun g : ℝ → ℝ => ∫ s₁, g s₁) (funext fun s₁ => ?_)
  by_cases hs1 : s₁ ∈ Ioo (-1 : ℝ) 1
  · have hpos : 0 < 1 - s₁ ^ 2 := by nlinarith [hs1.1, hs1.2]
    have hL_pos : 0 < chordR1 s₁ := Real.sqrt_pos.mpr hpos
    have hL_sq : chordR1 s₁ ^ 2 = 1 - s₁ ^ 2 := Real.sq_sqrt hpos.le
    have hiff : ∀ s₂ : ℝ, (s₁, s₂) ∈ D2 ↔ s₂ ∈ Ioo (-chordR1 s₁) (chordR1 s₁) := by
      intro s₂
      change (s₁ ^ 2 + s₂ ^ 2 < 1) ↔ (-chordR1 s₁ < s₂ ∧ s₂ < chordR1 s₁)
      constructor
      · intro hs2
        have hsq : s₂ ^ 2 < chordR1 s₁ ^ 2 := by linarith
        exact abs_lt.mp (by
          rw [← Real.sqrt_sq_eq_abs]
          exact (Real.sqrt_lt_sqrt (sq_nonneg s₂) hsq).trans_eq (Real.sqrt_sq hL_pos.le))
      · intro ⟨h1, h2⟩
        have hsq : s₂ ^ 2 < chordR1 s₁ ^ 2 := sq_lt_sq' h1 h2
        linarith
    have hind_eq : (fun s₂ : ℝ => D2.indicator f (s₁, s₂)) =
        (Ioo (-chordR1 s₁) (chordR1 s₁)).indicator (fun s₂ => f (s₁, s₂)) := by
      ext s₂
      by_cases hs2 : (s₁, s₂) ∈ D2
      · simp [hs2, (hiff s₂).mp hs2]
      · simp [hs2, mt (hiff s₂).mpr hs2]
    rw [hind_eq, integral_indicator isOpen_Ioo.measurableSet,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith),
      indicator_of_mem hs1]
  · have hemp : ∀ s₂ : ℝ, (s₁, s₂) ∉ D2 := by
      intro s₂ hs2
      apply hs1
      have h : s₁ ^ 2 + s₂ ^ 2 < 1 := hs2
      have hsq : s₁ ^ 2 < 1 ^ 2 := by nlinarith [sq_nonneg s₂]
      exact abs_lt.mp (by
        rw [← Real.sqrt_sq_eq_abs]
        exact (Real.sqrt_lt_sqrt (sq_nonneg s₁) hsq).trans_eq (by norm_num))
    simp [hemp, hs1]

/-- Coordinate swap on `D2`. -/
theorem setIntegral_D2_swap (f : ℝ × ℝ → ℝ) :
    (∫ q in D2, f (Prod.swap q) ∂μ2) = ∫ q in D2, f q ∂μ2 := by
  have hmp : MeasurePreserving Prod.swap μ2 μ2 := ⟨measurable_swap, Measure.prod_swap⟩
  have hpre : Prod.swap ⁻¹' D2 = D2 := by
    ext q
    change q.2 ^ 2 + q.1 ^ 2 < 1 ↔ q.1 ^ 2 + q.2 ^ 2 < 1
    rw [add_comm]
  have h := hmp.setIntegral_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding f D2
  rwa [hpre] at h

/-- Positivity and volume lower bound `0 < μ2.real D2` and `μ2.real D2 ≤ μ3.real B3`. -/
theorem area_D2_pos_and_le_vol_B3 : 0 < μ2.real D2 ∧ μ2.real D2 ≤ μ3.real B3 := by
  have hpos_D2 : 0 < μ2.real D2 := by
    have hsub : Ioo (-1 / 2 : ℝ) (1 / 2) ×ˢ Ioo (-1 / 2 : ℝ) (1 / 2) ⊆ D2 := by
      intro q ⟨hq1, hq2⟩
      show q.1 ^ 2 + q.2 ^ 2 < 1
      nlinarith [hq1.1, hq1.2, hq2.1, hq2.2]
    have hbox_meas : μ2 (Ioo (-1 / 2 : ℝ) (1 / 2) ×ˢ Ioo (-1 / 2 : ℝ) (1 / 2)) = 1 := by
      rw [Measure.prod_prod, Real.volume_Ioo]
      norm_num
    have hle_enn : (1 : ENNReal) ≤ μ2 D2 := hbox_meas ▸ measure_mono hsub
    rw [Measure.real, ENNReal.toReal_pos_iff]
    exact ⟨lt_of_lt_of_le zero_lt_one hle_enn, measure_D2_lt_top⟩
  have h_ibp_D2 : (∫ q in D2, ((1 - q.1 ^ 2 - q.2 ^ 2) - 2 * q.2 ^ 2) ∂μ2) = 0 := by
    rw [setIntegral_D2_eq_chord (by continuity)]
    have hzero : ∀ s₁ : ℝ,
        (∫ s₂ in (-chordR1 s₁)..(chordR1 s₁), ((1 - s₁ ^ 2 - s₂ ^ 2) - 2 * s₂ ^ 2)) = 0 := by
      intro s₁
      by_cases hs1 : 0 ≤ 1 - s₁ ^ 2
      · have hL_sq : chordR1 s₁ ^ 2 = 1 - s₁ ^ 2 := Real.sq_sqrt hs1
        have hderiv : ∀ s₂ ∈ uIcc (-chordR1 s₁) (chordR1 s₁),
            HasDerivAt (fun t : ℝ => (1 - s₁ ^ 2) * t - t ^ 3)
              ((1 - s₁ ^ 2 - s₂ ^ 2) - 2 * s₂ ^ 2) s₂ := by
          intro s₂ _
          have hd1 : HasDerivAt (fun t : ℝ => (1 - s₁ ^ 2) * t) ((1 - s₁ ^ 2) * 1) s₂ :=
            (hasDerivAt_id s₂).const_mul (1 - s₁ ^ 2)
          have hd2 : HasDerivAt (fun t : ℝ => t ^ 3) (3 * s₂ ^ (3 - 1)) s₂ := hasDerivAt_pow 3 s₂
          exact (hd1.sub hd2).congr_deriv (by ring)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          ((by continuity : Continuous fun s₂ : ℝ => (1 - s₁ ^ 2 - s₂ ^ 2) - 2 * s₂ ^ 2).intervalIntegrable _ _)]
        have hc3 : chordR1 s₁ ^ 3 = chordR1 s₁ ^ 2 * chordR1 s₁ := by ring
        have hcn3 : (-chordR1 s₁) ^ 3 = -(chordR1 s₁ ^ 2 * chordR1 s₁) := by ring
        rw [hc3, hcn3, hL_sq]
        ring
      · have hL0 : chordR1 s₁ = 0 := Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hs1)
        simp [hL0]
    simp [hzero]
  have hint_1 : IntegrableOn (fun _ : ℝ × ℝ => (1 : ℝ)) D2 μ2 :=
    integrableOn_D2_of_continuous continuous_const
  have hint_q1 : IntegrableOn (fun q : ℝ × ℝ => q.1 ^ 2) D2 μ2 :=
    integrableOn_D2_of_continuous (continuous_fst.pow 2)
  have hint_q2 : IntegrableOn (fun q : ℝ × ℝ => q.2 ^ 2) D2 μ2 :=
    integrableOn_D2_of_continuous (continuous_snd.pow 2)
  have h_q1_eq_q2 : (∫ q in D2, q.1 ^ 2 ∂μ2) = ∫ q in D2, q.2 ^ 2 ∂μ2 := by
    simpa using (setIntegral_D2_swap fun q : ℝ × ℝ => q.2 ^ 2)
  have hint_par : IntegrableOn (fun q : ℝ × ℝ => 1 - q.1 ^ 2 - q.2 ^ 2) D2 μ2 :=
    (hint_1.sub hint_q1).sub hint_q2
  have h_par_eq1 : (∫ q in D2, (1 - q.1 ^ 2 - q.2 ^ 2) ∂μ2) = 2 * ∫ q in D2, q.2 ^ 2 ∂μ2 := by
    have hsub : (∫ q in D2, ((1 - q.1 ^ 2 - q.2 ^ 2) - 2 * q.2 ^ 2) ∂μ2) =
        (∫ q in D2, (1 - q.1 ^ 2 - q.2 ^ 2) ∂μ2) - ∫ q in D2, 2 * q.2 ^ 2 ∂μ2 :=
      integral_sub hint_par (hint_q2.const_mul 2)
    rw [h_ibp_D2, integral_const_mul] at hsub
    linarith
  have h_par_eq2 : (∫ q in D2, (1 - q.1 ^ 2 - q.2 ^ 2) ∂μ2) =
      (∫ _q in D2, (1 : ℝ) ∂μ2) - 2 * ∫ q in D2, q.2 ^ 2 ∂μ2 := by
    have hsub1 : (∫ q in D2, (1 - q.1 ^ 2 - q.2 ^ 2) ∂μ2) =
        (∫ q in D2, (1 - q.1 ^ 2) ∂μ2) - ∫ q in D2, q.2 ^ 2 ∂μ2 :=
      integral_sub (hint_1.sub hint_q1) hint_q2
    have hsub2 : (∫ q in D2, (1 - q.1 ^ 2) ∂μ2) =
        (∫ _q in D2, (1 : ℝ) ∂μ2) - ∫ q in D2, q.1 ^ 2 ∂μ2 :=
      integral_sub hint_1 hint_q1
    rw [hsub1, hsub2, h_q1_eq_q2]
    ring
  have h_area_eq_int : μ2.real D2 = ∫ q in D2, 2 * (1 - q.1 ^ 2 - q.2 ^ 2) ∂μ2 := by
    have h1 : (∫ _q in D2, (1 : ℝ) ∂μ2) = μ2.real D2 := by simp [Measure.real]
    rw [integral_const_mul]
    linarith
  have h_vol_eq_int : μ3.real B3 = ∫ q in D2, 2 * chordR q ∂μ2 := by
    have h1 : μ3.real B3 = ∫ _p in B3, (1 : ℝ) ∂μ3 := by simp [Measure.real]
    rw [h1, setIntegral_B3_eq_D2_chord continuous_const]
    refine setIntegral_congr_fun isOpen_D2.measurableSet fun q _ => ?_
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]
    ring
  have h_le : μ2.real D2 ≤ μ3.real B3 := by
    rw [h_area_eq_int, h_vol_eq_int]
    have hch_cont : Continuous chordR :=
      Real.continuous_sqrt.comp ((continuous_const.sub (continuous_fst.pow 2)).sub (continuous_snd.pow 2))
    refine setIntegral_mono_on (hint_par.const_mul 2)
      ((integrableOn_D2_of_continuous hch_cont).const_mul 2) isOpen_D2.measurableSet fun q hq => ?_
    have h : q.1 ^ 2 + q.2 ^ 2 < 1 := hq
    have ht_nn : 0 ≤ 1 - q.1 ^ 2 - q.2 ^ 2 := by linarith
    have ht_le1 : 1 - q.1 ^ 2 - q.2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg q.1, sq_nonneg q.2]
    have hsq_le : (1 - q.1 ^ 2 - q.2 ^ 2) ^ 2 ≤ 1 - q.1 ^ 2 - q.2 ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hsq_le) (by norm_num)
  exact ⟨hpos_D2, h_le⟩

/-- Swapping `p.1.1 ↔ p.1.2` and `p.1.2 ↔ p.2` preserves `∫ p in B3, F p ∂μ3`. -/
def swap12 (p : P3) : P3 := ((p.1.2, p.1.1), p.2)
def swap23 (p : P3) : P3 := ((p.1.1, p.2), p.1.2)

theorem continuous_swap12 : Continuous swap12 :=
  ((continuous_snd.comp continuous_fst).prodMk (continuous_fst.comp continuous_fst)).prodMk continuous_snd

theorem continuous_swap23 : Continuous swap23 :=
  ((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk (continuous_snd.comp continuous_fst)

theorem setIntegral_B3_swap12 {F : P3 → ℝ} (hF : Continuous F) :
    (∫ p in B3, F (swap12 p) ∂μ3) = ∫ p in B3, F p ∂μ3 := by
  have hint1 : Integrable (B3.indicator F) μ3 :=
    (integrable_indicator_iff isOpen_B3.measurableSet).mpr (integrableOn_B3_of_continuous hF)
  have hint2 : Integrable (B3.indicator (F ∘ swap12)) μ3 :=
    (integrable_indicator_iff isOpen_B3.measurableSet).mpr
      (integrableOn_B3_of_continuous (hF.comp continuous_swap12))
  have hind_eq : B3.indicator (F ∘ swap12) = fun p => B3.indicator F (swap12 p) := by
    ext p
    have hmem : swap12 p ∈ B3 ↔ p ∈ B3 := by
      change (swap12 p).1.1 ^ 2 + (swap12 p).1.2 ^ 2 + (swap12 p).2 ^ 2 < 1 ↔
        p.1.1 ^ 2 + p.1.2 ^ 2 + p.2 ^ 2 < 1
      simp only [swap12]; constructor <;> intro h <;> linarith
    by_cases hp : p ∈ B3
    · simp [hp, hmem.mpr hp]
    · simp [hp, mt hmem.mp hp]
  change (∫ p in B3, (F ∘ swap12) p ∂μ3) = ∫ p in B3, F p ∂μ3
  rw [← integral_indicator isOpen_B3.measurableSet, ← integral_indicator isOpen_B3.measurableSet,
    integral_prod _ hint2, integral_prod _ hint1]
  have hGq2 : (fun q : ℝ × ℝ => ∫ s₃ : ℝ, B3.indicator (F ∘ swap12) (q, s₃)) =
      fun q : ℝ × ℝ => ∫ s₃ : ℝ, B3.indicator F ((q.2, q.1), s₃) := by
    ext q; rw [hind_eq]; rfl
  rw [hGq2]
  have hmp : MeasurePreserving Prod.swap μ2 μ2 := ⟨measurable_swap, Measure.prod_swap⟩
  exact hmp.integral_comp MeasurableEquiv.prodComm.measurableEmbedding
    (fun q : ℝ × ℝ => ∫ s₃ : ℝ, B3.indicator F (q, s₃))

theorem setIntegral_B3_swap23 {F : P3 → ℝ} (hF : Continuous F) :
    (∫ p in B3, F (swap23 p) ∂μ3) = ∫ p in B3, F p ∂μ3 := by
  have hint1 : Integrable (B3.indicator F) μ3 :=
    (integrable_indicator_iff isOpen_B3.measurableSet).mpr (integrableOn_B3_of_continuous hF)
  have hint2 : Integrable (B3.indicator (F ∘ swap23)) μ3 :=
    (integrable_indicator_iff isOpen_B3.measurableSet).mpr
      (integrableOn_B3_of_continuous (hF.comp continuous_swap23))
  have hind_eq : ∀ p : P3, B3.indicator (F ∘ swap23) p = B3.indicator F (swap23 p) := by
    intro p
    have hmem : swap23 p ∈ B3 ↔ p ∈ B3 := by
      change (swap23 p).1.1 ^ 2 + (swap23 p).1.2 ^ 2 + (swap23 p).2 ^ 2 < 1 ↔
        p.1.1 ^ 2 + p.1.2 ^ 2 + p.2 ^ 2 < 1
      simp only [swap23]; constructor <;> intro h <;> linarith
    by_cases hp : p ∈ B3
    · simp [hp, hmem.mpr hp]
    · simp [hp, mt hmem.mp hp]
  change (∫ p in B3, (F ∘ swap23) p ∂μ3) = ∫ p in B3, F p ∂μ3
  rw [← integral_indicator isOpen_B3.measurableSet, ← integral_indicator isOpen_B3.measurableSet,
    integral_prod _ hint2, integral_prod _ hint1,
    integral_prod _ hint2.integral_prod_left, integral_prod _ hint1.integral_prod_left]
  refine congrArg (fun g : ℝ → ℝ => ∫ s₁ : ℝ, g s₁) (funext fun s₁ => ?_)
  simp_rw [hind_eq]
  have h_slice_int : Integrable (Function.uncurry fun s₃ s₂ : ℝ => B3.indicator F ((s₁, s₂), s₃))
      ((volume : Measure ℝ).prod volume) := by
    set S₁ : Set (ℝ × ℝ) := {r | s₁ ^ 2 + r.2 ^ 2 + r.1 ^ 2 < 1}
    have hS1_open : IsOpen S₁ :=
      isOpen_lt ((continuous_const.add (continuous_snd.pow 2)).add (continuous_fst.pow 2)) continuous_const
    have hS1_sub : S₁ ⊆ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
      intro r hr
      have h : s₁ ^ 2 + r.2 ^ 2 + r.1 ^ 2 < 1 := hr
      refine ⟨⟨by nlinarith [sq_nonneg s₁, sq_nonneg r.2], by nlinarith [sq_nonneg s₁, sq_nonneg r.2]⟩,
        ⟨by nlinarith [sq_nonneg s₁, sq_nonneg r.1], by nlinarith [sq_nonneg s₁, sq_nonneg r.1]⟩⟩
    have hcont_slice : Continuous (fun r : ℝ × ℝ => F ((s₁, r.2), r.1)) :=
      hF.comp ((continuous_const.prodMk continuous_snd).prodMk continuous_fst)
    have hint_on : IntegrableOn (fun r : ℝ × ℝ => F ((s₁, r.2), r.1)) S₁
        ((volume : Measure ℝ).prod volume) :=
      (hcont_slice.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hS1_sub
    have hind_slice : (Function.uncurry fun s₃ s₂ : ℝ => B3.indicator F ((s₁, s₂), s₃)) =
        S₁.indicator (fun r : ℝ × ℝ => F ((s₁, r.2), r.1)) := by
      ext ⟨s₃, s₂⟩
      by_cases hm : ((s₁, s₂), s₃) ∈ B3
      · have hm' : (s₃, s₂) ∈ S₁ := hm
        simp [hm, hm']
      · have hm' : (s₃, s₂) ∉ S₁ := hm
        simp [hm, hm']
    rw [hind_slice]
    exact (integrable_indicator_iff hS1_open.measurableSet).mpr hint_on
  exact integral_integral_swap h_slice_int

/-- Directional partial derivatives `d1` and `d2`, and scalar Laplacian `lap3` on `Vec3`. -/
def d1 (g : Vec3 → ℝ) (i : Fin 3) (z : Vec3) : ℝ :=
  (fderiv ℝ g z) (basisVec i)

def d2 (g : Vec3 → ℝ) (i : Fin 3) (z : Vec3) : ℝ :=
  d1 (d1 g i) i z

def lap3 (g : Vec3 → ℝ) (z : Vec3) : ℝ :=
  d2 g 0 z + d2 g 1 z + d2 g 2 z

theorem contDiff_d1 {n : ℕ} {g : Vec3 → ℝ} (hg : ContDiff ℝ (n + 1 : ℕ) g) (i : Fin 3) :
    ContDiff ℝ n (d1 g i) := by
  have hdf : ContDiff ℝ n (fderiv ℝ g) := (contDiff_succ_iff_fderiv.mp hg).2.2
  exact (ContinuousLinearMap.apply ℝ ℝ (basisVec i)).contDiff.comp hdf

theorem hasFDerivAt_d1_of_contDiff_two {g : Vec3 → ℝ} (hg : ContDiff ℝ 2 g) (i : Fin 3) (z : Vec3) :
    HasFDerivAt (d1 g i) ((ContinuousLinearMap.apply ℝ ℝ (basisVec i)).comp (fderiv ℝ (fderiv ℝ g) z)) z := by
  have hdf : ContDiff ℝ 1 (fderiv ℝ g) := (contDiff_succ_iff_fderiv.mp (hg : ContDiff ℝ (1 + 1 : ℕ) g)).2.2
  exact (ContinuousLinearMap.apply ℝ ℝ (basisVec i)).hasFDerivAt.comp z
    ((hdf.differentiable one_ne_zero z).hasFDerivAt)

theorem d1_d1_eq_sndFDeriv {g : Vec3 → ℝ} (hg : ContDiff ℝ 2 g) (i j : Fin 3) (z : Vec3) :
    d1 (d1 g i) j z = ((fderiv ℝ (fderiv ℝ g) z) (basisVec j)) (basisVec i) := by
  change (fderiv ℝ (d1 g i) z) (basisVec j) = _
  rw [(hasFDerivAt_d1_of_contDiff_two hg i z).fderiv]
  rfl

theorem comm_d1 {g : Vec3 → ℝ} (hg : ContDiff ℝ 2 g) (i j : Fin 3) (z : Vec3) :
    d1 (d1 g i) j z = d1 (d1 g j) i z := by
  rw [d1_d1_eq_sndFDeriv hg i j z, d1_d1_eq_sndFDeriv hg j i z]
  exact ((hg.contDiffAt (x := z)).isSymmSndFDerivAt (by simp)) (basisVec j) (basisVec i)

/-- Last-coordinate chord integration by parts with `(1 - ‖z‖²)` weight on `B3`. -/
theorem ibp_last_coord {g : Vec3 → ℝ} (hg : ContDiff ℝ 2 g) :
    (∫ p in B3, (-2 * p.2 * d1 g 2 (emb3 p) +
        (1 - p.1.1 ^ 2 - p.1.2 ^ 2 - p.2 ^ 2) * d2 g 2 (emb3 p)) ∂μ3) = 0 := by
  have hd1_cd : ContDiff ℝ 1 (d1 g 2) := contDiff_d1 hg 2
  have hd2_cont : Continuous (d2 g 2) := (contDiff_d1 hd1_cd 2).continuous
  have hF_cont : Continuous (fun p : P3 =>
      -2 * p.2 * d1 g 2 (emb3 p) +
        (1 - p.1.1 ^ 2 - p.1.2 ^ 2 - p.2 ^ 2) * d2 g 2 (emb3 p)) := by
    refine (((continuous_const.mul continuous_snd).mul (hd1_cd.continuous.comp continuous_emb3)).add ?_)
    exact (((continuous_const.sub ((continuous_fst.comp continuous_fst).pow 2)).sub
      ((continuous_snd.comp continuous_fst).pow 2)).sub (continuous_snd.pow 2)).mul
      (hd2_cont.comp continuous_emb3)
  rw [setIntegral_B3_eq_D2_chord hF_cont]
  have hzero : ∀ q ∈ D2,
      (∫ s in (-chordR q)..(chordR q),
        (-2 * s * d1 g 2 (emb3 (q, s)) +
          (1 - q.1 ^ 2 - q.2 ^ 2 - s ^ 2) * d2 g 2 (emb3 (q, s)))) = 0 := by
    intro q hq
    have hpos : 0 < 1 - q.1 ^ 2 - q.2 ^ 2 := by have h : q.1 ^ 2 + q.2 ^ 2 < 1 := hq; linarith
    have hL_sq : chordR q ^ 2 = 1 - q.1 ^ 2 - q.2 ^ 2 := Real.sq_sqrt hpos.le
    have hderiv : ∀ s ∈ uIcc (-chordR q) (chordR q),
        HasDerivAt (fun t : ℝ => (1 - q.1 ^ 2 - q.2 ^ 2 - t ^ 2) * d1 g 2 (emb3 (q, t)))
          (-2 * s * d1 g 2 (emb3 (q, s)) +
            (1 - q.1 ^ 2 - q.2 ^ 2 - s ^ 2) * d2 g 2 (emb3 (q, s))) s := by
      intro s _
      have hd_poly : HasDerivAt (fun t : ℝ => 1 - q.1 ^ 2 - q.2 ^ 2 - t ^ 2) (-2 * s) s :=
        ((hasDerivAt_const s (1 - q.1 ^ 2 - q.2 ^ 2)).sub (hasDerivAt_pow 2 s)).congr_deriv (by ring)
      have hd1_diff : Differentiable ℝ (d1 g 2) := hd1_cd.differentiable one_ne_zero
      have hd_g : HasDerivAt (fun t : ℝ => d1 g 2 (emb3 (q, t))) (d2 g 2 (emb3 (q, s))) s := by
        unfold d2
        exact (hd1_diff (emb3 (q, s))).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_emb3_last q s)
      exact (hd_poly.mul hd_g).congr_deriv (by ring)
    have hint_s : IntervalIntegrable
        (fun s : ℝ => -2 * s * d1 g 2 (emb3 (q, s)) +
          (1 - q.1 ^ 2 - q.2 ^ 2 - s ^ 2) * d2 g 2 (emb3 (q, s)))
        volume (-chordR q) (chordR q) :=
      (hF_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_s]
    have h1 : 1 - q.1 ^ 2 - q.2 ^ 2 - chordR q ^ 2 = 0 := by linarith
    have h2 : 1 - q.1 ^ 2 - q.2 ^ 2 - (-chordR q) ^ 2 = 0 := by nlinarith
    rw [h1, h2, zero_mul, zero_mul, sub_zero]
  rw [setIntegral_congr_fun isOpen_D2.measurableSet hzero, integral_zero]

/-- Linear coordinate-permutation maps on `Vec3` matching `swap23` and `swap23 ∘ swap12`. -/
def linSwap23 : Vec3 →L[ℝ] Vec3 :=
  ((InnerProductSpace.toDual ℝ Vec3 (basisVec 0)).smulRight (basisVec 0)) +
    ((InnerProductSpace.toDual ℝ Vec3 (basisVec 2)).smulRight (basisVec 1)) +
    ((InnerProductSpace.toDual ℝ Vec3 (basisVec 1)).smulRight (basisVec 2))

def linRot02 : Vec3 →L[ℝ] Vec3 :=
  ((InnerProductSpace.toDual ℝ Vec3 (basisVec 2)).smulRight (basisVec 0)) +
    ((InnerProductSpace.toDual ℝ Vec3 (basisVec 0)).smulRight (basisVec 1)) +
    ((InnerProductSpace.toDual ℝ Vec3 (basisVec 1)).smulRight (basisVec 2))

private lemma inner_basisVec_ne : ∀ i j : Fin 3, i ≠ j → ⟪basisVec i, basisVec j⟫_ℝ = 0 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp_all [basisVec, stdBasis, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]

private lemma norm_basisVec_eq_one (i : Fin 3) : ‖basisVec i‖ = 1 := by
  fin_cases i <;> simp [basisVec, stdBasis]

private lemma linSwap23_props :
    linSwap23 (basisVec 2) = basisVec 1 ∧
    ∀ p : P3, linSwap23 (emb3 (swap23 p)) = emb3 p := by
  have hb0 : linSwap23 (basisVec 0) = basisVec 0 := by
    simp [linSwap23, norm_basisVec_eq_one, inner_basisVec_ne 2 0 (by decide), inner_basisVec_ne 1 0 (by decide)]
  have hb1 : linSwap23 (basisVec 1) = basisVec 2 := by
    simp [linSwap23, norm_basisVec_eq_one, inner_basisVec_ne 0 1 (by decide), inner_basisVec_ne 2 1 (by decide)]
  have hb2 : linSwap23 (basisVec 2) = basisVec 1 := by
    simp [linSwap23, norm_basisVec_eq_one, inner_basisVec_ne 0 2 (by decide), inner_basisVec_ne 1 2 (by decide)]
  refine ⟨hb2, fun p => ?_⟩
  simp only [emb3, swap23, map_add, map_smul, hb0, hb1, hb2]
  abel_nf

private lemma linRot02_props :
    linRot02 (basisVec 2) = basisVec 0 ∧
    ∀ p : P3, linRot02 (emb3 (swap23 (swap12 p))) = emb3 p := by
  have hb0 : linRot02 (basisVec 0) = basisVec 1 := by
    simp [linRot02, norm_basisVec_eq_one, inner_basisVec_ne 2 0 (by decide), inner_basisVec_ne 1 0 (by decide)]
  have hb1 : linRot02 (basisVec 1) = basisVec 2 := by
    simp [linRot02, norm_basisVec_eq_one, inner_basisVec_ne 2 1 (by decide), inner_basisVec_ne 0 1 (by decide)]
  have hb2 : linRot02 (basisVec 2) = basisVec 0 := by
    simp [linRot02, norm_basisVec_eq_one, inner_basisVec_ne 0 2 (by decide), inner_basisVec_ne 1 2 (by decide)]
  refine ⟨hb2, fun p => ?_⟩
  simp only [emb3, swap23, swap12, map_add, map_smul, hb0, hb1, hb2]
  abel_nf

private lemma d1_d2_comp_lin {g : Vec3 → ℝ} (hg : ContDiff ℝ 2 g)
    (L : Vec3 →L[ℝ] Vec3) {k : Fin 3} (hk : L (basisVec 2) = basisVec k) (z : Vec3) :
    d1 (g ∘ L) 2 z = d1 g k (L z) ∧ d2 (g ∘ L) 2 z = d2 g k (L z) := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le one_le_two
  have hd1_eq : ∀ w : Vec3, d1 (g ∘ L) 2 w = d1 g k (L w) := by
    intro w
    unfold d1
    have hfd := ((hg1.differentiable one_ne_zero (L w)).hasFDerivAt.comp w L.hasFDerivAt).fderiv
    change (fderiv ℝ (g ∘ L) w) (basisVec 2) = _
    rw [hfd, ContinuousLinearMap.comp_apply, hk]
  refine ⟨hd1_eq z, ?_⟩
  unfold d2
  have hd1_fun : d1 (g ∘ L) 2 = (d1 g k) ∘ L := funext hd1_eq
  rw [hd1_fun]
  unfold d1
  have hd1_cd : ContDiff ℝ 1 (d1 g k) := contDiff_d1 hg k
  have hfd2 := ((hd1_cd.differentiable one_ne_zero (L z)).hasFDerivAt.comp z L.hasFDerivAt).fderiv
  change (fderiv ℝ (d1 g k ∘ L) z) (basisVec 2) = _
  rw [hfd2, ContinuousLinearMap.comp_apply, hk]
  rfl

/-- For `C^2` harmonic `g` on `closedBall 0 1`, `∫ p in B3, (fderiv ℝ g (emb3 p)) (emb3 p) ∂μ3 = 0`. -/
theorem radial_deriv_integral_eq_zero {g : Vec3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hlap : ∀ z ∈ closedBall (0 : Vec3) 1, lap3 g z = 0) :
    (∫ p in B3, (fderiv ℝ g (emb3 p)) (emb3 p) ∂μ3) = 0 := by
  have hibp2 := ibp_last_coord hg
  set F1 : P3 → ℝ := fun p =>
    -2 * p.2 * d1 (g ∘ linSwap23) 2 (emb3 p) +
      (1 - p.1.1 ^ 2 - p.1.2 ^ 2 - p.2 ^ 2) * d2 (g ∘ linSwap23) 2 (emb3 p)
  set F0 : P3 → ℝ := fun p =>
    -2 * p.2 * d1 (g ∘ linRot02) 2 (emb3 p) +
      (1 - p.1.1 ^ 2 - p.1.2 ^ 2 - p.2 ^ 2) * d2 (g ∘ linRot02) 2 (emb3 p)
  have hF1_cont : Continuous F1 := by
    have hd1c := (contDiff_d1 (hg.comp linSwap23.contDiff) 2).continuous
    have hd2c := (contDiff_d1 (contDiff_d1 (hg.comp linSwap23.contDiff) 2) 2).continuous
    exact (((continuous_const.mul continuous_snd).mul (hd1c.comp continuous_emb3)).add
      ((((continuous_const.sub ((continuous_fst.comp continuous_fst).pow 2)).sub
        ((continuous_snd.comp continuous_fst).pow 2)).sub (continuous_snd.pow 2)).mul
        (hd2c.comp continuous_emb3)))
  have hF0_cont : Continuous F0 := by
    have hd1c := (contDiff_d1 (hg.comp linRot02.contDiff) 2).continuous
    have hd2c := (contDiff_d1 (contDiff_d1 (hg.comp linRot02.contDiff) 2) 2).continuous
    exact (((continuous_const.mul continuous_snd).mul (hd1c.comp continuous_emb3)).add
      ((((continuous_const.sub ((continuous_fst.comp continuous_fst).pow 2)).sub
        ((continuous_snd.comp continuous_fst).pow 2)).sub (continuous_snd.pow 2)).mul
        (hd2c.comp continuous_emb3)))
  have hibp1_sw : (∫ p in B3, F1 (swap23 p) ∂μ3) = 0 :=
    (setIntegral_B3_swap23 hF1_cont).trans (ibp_last_coord (hg.comp linSwap23.contDiff))
  have hibp0_sw : (∫ p in B3, F0 (swap23 (swap12 p)) ∂μ3) = 0 := by
    have h1 := setIntegral_B3_swap12 (F := F0 ∘ swap23) (hF0_cont.comp continuous_swap23)
    have h2 := setIntegral_B3_swap23 hF0_cont
    exact (h1.trans h2).trans (ibp_last_coord (hg.comp linRot02.contDiff))
  have hibp1 : (∫ p in B3, (-2 * p.1.2 * d1 g 1 (emb3 p) +
      (1 - p.1.1 ^ 2 - p.1.2 ^ 2 - p.2 ^ 2) * d2 g 1 (emb3 p)) ∂μ3) = 0 := by
    refine Eq.trans ?_ hibp1_sw
    refine congrArg (fun f : P3 → ℝ => ∫ p in B3, f p ∂μ3) (funext fun p => ?_)
    dsimp only [F1]
    rcases d1_d2_comp_lin hg linSwap23 linSwap23_props.1 (emb3 (swap23 p)) with ⟨hd1, hd2⟩
    rw [hd1, hd2, linSwap23_props.2 p]
    simp only [swap23]
    ring
  have hibp0 : (∫ p in B3, (-2 * p.1.1 * d1 g 0 (emb3 p) +
      (1 - p.1.1 ^ 2 - p.1.2 ^ 2 - p.2 ^ 2) * d2 g 0 (emb3 p)) ∂μ3) = 0 := by
    refine Eq.trans ?_ hibp0_sw
    refine congrArg (fun f : P3 → ℝ => ∫ p in B3, f p ∂μ3) (funext fun p => ?_)
    dsimp only [F0]
    rcases d1_d2_comp_lin hg linRot02 linRot02_props.1 (emb3 (swap23 (swap12 p))) with ⟨hd1, hd2⟩
    rw [hd1, hd2, linRot02_props.2 p]
    simp only [swap23, swap12]
    ring
  have hw_poly : Continuous (fun p : P3 => 1 - p.1.1 ^ 2 - p.1.2 ^ 2 - p.2 ^ 2) :=
    (((continuous_const.sub ((continuous_fst.comp continuous_fst).pow 2)).sub
      ((continuous_snd.comp continuous_fst).pow 2)).sub (continuous_snd.pow 2))
  have hint0 : IntegrableOn (fun p : P3 =>
      -2 * p.1.1 * d1 g 0 (emb3 p) + (1 - p.1.1 ^ 2 - p.1.2 ^ 2 - p.2 ^ 2) * d2 g 0 (emb3 p)) B3 μ3 :=
    integrableOn_B3_of_continuous
      (((continuous_const.mul (continuous_fst.comp continuous_fst)).mul
        ((contDiff_d1 hg 0).continuous.comp continuous_emb3)).add
        (hw_poly.mul ((contDiff_d1 (contDiff_d1 hg 0) 0).continuous.comp continuous_emb3)))
  have hint1 : IntegrableOn (fun p : P3 =>
      -2 * p.1.2 * d1 g 1 (emb3 p) + (1 - p.1.1 ^ 2 - p.1.2 ^ 2 - p.2 ^ 2) * d2 g 1 (emb3 p)) B3 μ3 :=
    integrableOn_B3_of_continuous
      (((continuous_const.mul (continuous_snd.comp continuous_fst)).mul
        ((contDiff_d1 hg 1).continuous.comp continuous_emb3)).add
        (hw_poly.mul ((contDiff_d1 (contDiff_d1 hg 1) 1).continuous.comp continuous_emb3)))
  have hint2 : IntegrableOn (fun p : P3 =>
      -2 * p.2 * d1 g 2 (emb3 p) + (1 - p.1.1 ^ 2 - p.1.2 ^ 2 - p.2 ^ 2) * d2 g 2 (emb3 p)) B3 μ3 :=
    integrableOn_B3_of_continuous
      (((continuous_const.mul continuous_snd).mul
        ((contDiff_d1 hg 2).continuous.comp continuous_emb3)).add
        (hw_poly.mul ((contDiff_d1 (contDiff_d1 hg 2) 2).continuous.comp continuous_emb3)))
  have hsum0 : (∫ p in B3,
      ((-2 * p.1.1 * d1 g 0 (emb3 p) + (1 - p.1.1 ^ 2 - p.1.2 ^ 2 - p.2 ^ 2) * d2 g 0 (emb3 p)) +
       (-2 * p.1.2 * d1 g 1 (emb3 p) + (1 - p.1.1 ^ 2 - p.1.2 ^ 2 - p.2 ^ 2) * d2 g 1 (emb3 p)) +
       (-2 * p.2 * d1 g 2 (emb3 p) + (1 - p.1.1 ^ 2 - p.1.2 ^ 2 - p.2 ^ 2) * d2 g 2 (emb3 p))) ∂μ3) = 0 := by
    have ha1 : (∫ p in B3,
        ((-2 * p.1.1 * d1 g 0 (emb3 p) + (1 - p.1.1 ^ 2 - p.1.2 ^ 2 - p.2 ^ 2) * d2 g 0 (emb3 p)) +
         (-2 * p.1.2 * d1 g 1 (emb3 p) + (1 - p.1.1 ^ 2 - p.1.2 ^ 2 - p.2 ^ 2) * d2 g 1 (emb3 p)) +
         (-2 * p.2 * d1 g 2 (emb3 p) + (1 - p.1.1 ^ 2 - p.1.2 ^ 2 - p.2 ^ 2) * d2 g 2 (emb3 p))) ∂μ3) =
        (∫ p in B3,
          ((-2 * p.1.1 * d1 g 0 (emb3 p) + (1 - p.1.1 ^ 2 - p.1.2 ^ 2 - p.2 ^ 2) * d2 g 0 (emb3 p)) +
           (-2 * p.1.2 * d1 g 1 (emb3 p) + (1 - p.1.1 ^ 2 - p.1.2 ^ 2 - p.2 ^ 2) * d2 g 1 (emb3 p))) ∂μ3) +
        (∫ p in B3, (-2 * p.2 * d1 g 2 (emb3 p) + (1 - p.1.1 ^ 2 - p.1.2 ^ 2 - p.2 ^ 2) * d2 g 2 (emb3 p)) ∂μ3) :=
      integral_add (hint0.add hint1) hint2
    have ha2 : (∫ p in B3,
        ((-2 * p.1.1 * d1 g 0 (emb3 p) + (1 - p.1.1 ^ 2 - p.1.2 ^ 2 - p.2 ^ 2) * d2 g 0 (emb3 p)) +
         (-2 * p.1.2 * d1 g 1 (emb3 p) + (1 - p.1.1 ^ 2 - p.1.2 ^ 2 - p.2 ^ 2) * d2 g 1 (emb3 p))) ∂μ3) =
        (∫ p in B3, (-2 * p.1.1 * d1 g 0 (emb3 p) + (1 - p.1.1 ^ 2 - p.1.2 ^ 2 - p.2 ^ 2) * d2 g 0 (emb3 p)) ∂μ3) +
        (∫ p in B3, (-2 * p.1.2 * d1 g 1 (emb3 p) + (1 - p.1.1 ^ 2 - p.1.2 ^ 2 - p.2 ^ 2) * d2 g 1 (emb3 p)) ∂μ3) :=
      integral_add hint0 hint1
    rw [ha1, ha2, hibp0, hibp1, hibp2, add_zero, add_zero]
  have hcongr : (∫ p in B3, (-2 * (fderiv ℝ g (emb3 p)) (emb3 p)) ∂μ3) = 0 := by
    refine Eq.trans ?_ hsum0
    refine setIntegral_congr_fun isOpen_B3.measurableSet fun p hp => ?_
    have hlap_p : d2 g 0 (emb3 p) + d2 g 1 (emb3 p) + d2 g 2 (emb3 p) = 0 :=
      hlap (emb3 p) (emb3_mem_closedBall_of_mem_B3 hp)
    have hlin : (fderiv ℝ g (emb3 p)) (emb3 p) =
        p.1.1 * d1 g 0 (emb3 p) + p.1.2 * d1 g 1 (emb3 p) + p.2 * d1 g 2 (emb3 p) := by
      unfold emb3 d1
      simp only [map_add, map_smul, smul_eq_mul]
    rw [hlin]
    linear_combination -(1 - p.1.1 ^ 2 - p.1.2 ^ 2 - p.2 ^ 2) * hlap_p
  rw [integral_const_mul] at hcongr
  linarith

/-- Ball Mean Value Property for `ContDiff ℝ 2` harmonic scalar functions on `closedBall 0 1`. -/
theorem ball_mean_value {h : Vec3 → ℝ} (hh : ContDiff ℝ 2 h)
    (hlap : ∀ z ∈ closedBall (0 : Vec3) 1, lap3 h z = 0) :
    (∫ p in B3, h (emb3 p) ∂μ3) = μ3.real B3 * h 0 := by
  have hh1 : ContDiff ℝ 1 h := hh.of_le one_le_two
  have hh_diff : Differentiable ℝ h := hh1.differentiable one_ne_zero
  rcases ((isCompact_closedBall (0 : Vec3) 1).image hh.continuous.norm).bddAbove with ⟨Mh₀, hMh₀⟩
  rcases ((isCompact_closedBall (0 : Vec3) 1).image
    (hh1.continuous_fderiv one_ne_zero).norm).bddAbove with ⟨MDh₀, hMDh₀⟩
  obtain ⟨Mh, hMh_def⟩ : ∃ Mh : ℝ, Mh = max 0 Mh₀ + 1 := ⟨_, rfl⟩
  obtain ⟨MDh, hMDh_def⟩ : ∃ MDh : ℝ, MDh = max 0 MDh₀ + 1 := ⟨_, rfl⟩
  have h_le : ∀ z ∈ closedBall (0 : Vec3) 1, ‖h z‖ ≤ Mh ∧ ‖fderiv ℝ h z‖ ≤ MDh := by
    intro z hz
    refine ⟨?_, ?_⟩
    · have hm := hMh₀ ⟨z, hz, rfl⟩; rw [hMh_def]; linarith [le_max_right (0 : ℝ) Mh₀]
    · have hm := hMDh₀ ⟨z, hz, rfl⟩; rw [hMDh_def]; linarith [le_max_right (0 : ℝ) MDh₀]
  obtain ⟨ϕ, hϕ_def⟩ : ∃ ϕ : ℝ → ℝ, ϕ = fun t => ∫ p in B3, h (t • emb3 p) ∂μ3 := ⟨_, rfl⟩
  have htz_mem : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → ∀ {p : P3}, p ∈ B3 →
      t • emb3 p ∈ closedBall (0 : Vec3) 1 := by
    intro t ht p hp
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
    have hp1 : ‖emb3 p‖ ≤ 1 := by
      have hm := emb3_mem_closedBall_of_mem_B3 hp
      rwa [mem_closedBall, dist_zero_right] at hm
    nlinarith [ht.2, norm_nonneg (emb3 p)]
  have hsmul_cont : ∀ c : ℝ, Continuous (fun p : P3 => c • emb3 p) :=
    fun c => (continuous_const : Continuous fun _ : P3 => c).smul continuous_emb3
  have hF_cont : ∀ c : ℝ, Continuous (fun p : P3 => h (c • emb3 p)) :=
    fun c => hh.continuous.comp (hsmul_cont c)
  have hF'_cont : ∀ c : ℝ, Continuous (fun p : P3 => (fderiv ℝ h (c • emb3 p)) (emb3 p)) :=
    fun c => ((hh1.continuous_fderiv one_ne_zero).comp (hsmul_cont c)).clm_apply continuous_emb3
  have hϕ_cont : ContinuousOn ϕ (Icc 0 1) := by
    rw [Metric.continuousOn_iff]
    intro t₀ ht₀ ε hε
    have huc := (isCompact_closedBall (0 : Vec3) 1).uniformContinuousOn_of_continuous
      hh.continuous.continuousOn
    have hvol_nn : 0 ≤ μ3.real B3 := ENNReal.toReal_nonneg
    rcases Metric.uniformContinuousOn_iff.mp huc (ε / (μ3.real B3 + 1)) (by positivity) with
      ⟨δ, hδ_pos, hδ⟩
    refine ⟨δ, hδ_pos, fun t ht hdist => ?_⟩
    rw [Real.dist_eq, hϕ_def, ← integral_sub (integrableOn_B3_of_continuous (hF_cont t))
      (integrableOn_B3_of_continuous (hF_cont t₀)), ← Real.norm_eq_abs]
    have hle := norm_integral_le_of_norm_le (μ := μ3.restrict B3)
      (integrable_const (ε / (μ3.real B3 + 1)))
      (by
        filter_upwards [ae_restrict_mem isOpen_B3.measurableSet] with p hp
        have hd_p : dist (t • emb3 p) (t₀ • emb3 p) < δ := by
          rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
          rw [Real.dist_eq] at hdist
          have hp1 : ‖emb3 p‖ ≤ 1 := by
            have hm := emb3_mem_closedBall_of_mem_B3 hp
            rwa [mem_closedBall, dist_zero_right] at hm
          nlinarith [norm_nonneg (emb3 p), abs_nonneg (t - t₀)]
        have hh_d := hδ (t • emb3 p) (htz_mem ht hp) (t₀ • emb3 p) (htz_mem ht₀ hp) hd_p
        rw [Real.dist_eq, ← Real.norm_eq_abs] at hh_d
        exact hh_d.le)
    simp only [integral_const, smul_eq_mul] at hle
    have hlt : μ3.real B3 * (ε / (μ3.real B3 + 1)) < (μ3.real B3 + 1) * (ε / (μ3.real B3 + 1)) :=
      mul_lt_mul_of_pos_right (by linarith) (by positivity)
    have hcanc : (μ3.real B3 + 1) * (ε / (μ3.real B3 + 1)) = ε :=
      mul_div_cancel₀ ε (by positivity)
    have hmeas_eq : Measure.real (μ3.restrict B3) univ = μ3.real B3 := by
      simp [Measure.real, Measure.restrict_apply]
    rw [hmeas_eq] at hle
    change ‖∫ p in B3, (h (t • emb3 p) - h (t₀ • emb3 p)) ∂μ3‖ < ε
    linarith
  have hϕ_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt ϕ 0 t := by
    intro t ht
    rw [hϕ_def]
    have hs_nhds : Icc (0 : ℝ) 1 ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have h_dom := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ3.restrict B3)
      (F := fun s p => h (s • emb3 p))
      (F' := fun s p => (fderiv ℝ h (s • emb3 p)) (emb3 p))
      (bound := fun _ => MDh)
      hs_nhds
      (Eventually.of_forall fun s => (hF_cont s).aestronglyMeasurable)
      (integrableOn_B3_of_continuous (hF_cont t))
      (hF'_cont t).aestronglyMeasurable
      (by
        filter_upwards [ae_restrict_mem isOpen_B3.measurableSet] with p hp s hs
        calc
          ‖(fderiv ℝ h (s • emb3 p)) (emb3 p)‖ ≤ ‖fderiv ℝ h (s • emb3 p)‖ * ‖emb3 p‖ :=
            ContinuousLinearMap.le_opNorm _ _
          _ ≤ MDh * 1 := by
            have hp1 : ‖emb3 p‖ ≤ 1 := by
              have hm := emb3_mem_closedBall_of_mem_B3 hp
              rwa [mem_closedBall, dist_zero_right] at hm
            exact mul_le_mul (h_le _ (htz_mem hs hp)).2 hp1 (norm_nonneg _)
              (le_trans (norm_nonneg _) (h_le 0 (mem_closedBall_self zero_le_one)).2)
          _ = MDh := mul_one _)
      (integrable_const MDh)
      (by
        filter_upwards [ae_restrict_mem isOpen_B3.measurableSet] with p _ s _
        have hd_smul : HasDerivAt (fun τ : ℝ => τ • emb3 p) (emb3 p) s := by
          simpa using (hasDerivAt_id s).smul_const (emb3 p)
        exact (hh_diff (s • emb3 p)).hasFDerivAt.comp_hasDerivAt s hd_smul)
    set L_t : Vec3 →L[ℝ] Vec3 := t • ContinuousLinearMap.id ℝ Vec3
    have h_gt_cd : ContDiff ℝ 2 (fun z : Vec3 => h (t • z)) :=
      hh.comp L_t.contDiff
    have h_gt_d1 : ∀ (i : Fin 3) (z : Vec3),
        d1 (fun w => h (t • w)) i z = t * d1 h i (t • z) := by
      intro i z
      unfold d1
      have hfd := ((hh_diff (L_t z)).hasFDerivAt.comp z L_t.hasFDerivAt).fderiv
      change (fderiv ℝ (h ∘ L_t) z) (basisVec i) = _
      rw [hfd]
      simp [L_t, smul_eq_mul]
    have h_gt_d2 : ∀ (i : Fin 3) (z : Vec3),
        d2 (fun w => h (t • w)) i z = t ^ 2 * d2 h i (t • z) := by
      intro i z
      unfold d2
      have hfn : d1 (fun w => h (t • w)) i = fun z => t * d1 h i (t • z) := funext (h_gt_d1 i)
      rw [hfn]
      unfold d1
      have hd1_diff : Differentiable ℝ (d1 h i) := (contDiff_d1 hh i).differentiable one_ne_zero
      have hfd := (((hd1_diff (L_t z)).hasFDerivAt.comp z L_t.hasFDerivAt).const_mul t).fderiv
      change (fderiv ℝ (fun y => t * (d1 h i ∘ L_t) y) z) (basisVec i) = _
      rw [hfd]
      unfold d1
      simp only [L_t, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
      ring
    have h_gt_lap : ∀ z ∈ closedBall (0 : Vec3) 1, lap3 (fun w => h (t • w)) z = 0 := by
      intro z hz
      unfold lap3
      rw [h_gt_d2 0 z, h_gt_d2 1 z, h_gt_d2 2 z]
      have hmem : t • z ∈ closedBall (0 : Vec3) 1 := by
        rw [mem_closedBall, dist_zero_right] at hz ⊢
        rw [norm_smul, Real.norm_of_nonneg ht.1.le]
        nlinarith [ht.2, norm_nonneg z]
      have hz0 := hlap (t • z) hmem
      unfold lap3 at hz0
      linear_combination t ^ 2 * hz0
    have hrad0 := radial_deriv_integral_eq_zero h_gt_cd h_gt_lap
    have hrad_scale : (∫ p in B3, (fderiv ℝ (fun w => h (t • w)) (emb3 p)) (emb3 p) ∂μ3) =
        t * ∫ p in B3, (fderiv ℝ h (t • emb3 p)) (emb3 p) ∂μ3 := by
      rw [← integral_const_mul]
      refine congrArg (fun f : P3 → ℝ => ∫ p in B3, f p ∂μ3) (funext fun p => ?_)
      have hfd := ((hh_diff (L_t (emb3 p))).hasFDerivAt.comp (emb3 p) L_t.hasFDerivAt).fderiv
      change (fderiv ℝ (h ∘ L_t) (emb3 p)) (emb3 p) = _
      rw [hfd]
      simp [L_t, smul_eq_mul]
    rw [hrad_scale] at hrad0
    have hint_zero : (∫ p in B3, (fderiv ℝ h (t • emb3 p)) (emb3 p) ∂μ3) = 0 :=
      (mul_eq_zero.mp hrad0).resolve_left ht.1.ne'
    exact h_dom.2.congr_deriv hint_zero
  rcases exists_hasDerivAt_eq_slope ϕ (fun _ => 0) zero_lt_one hϕ_cont hϕ_deriv with ⟨_, _, hc⟩
  have h10 : ϕ 1 = ϕ 0 := by linarith
  rw [hϕ_def] at h10
  simpa [Measure.real, mul_comm] using h10

/-- Unit-ball derivative bound `|d1 u 2 0| ≤ 2 * M` for `ContDiff ℝ 3` harmonic `u`. -/
theorem abs_d1_two_zero_le_two_mul {u : Vec3 → ℝ} (hu : ContDiff ℝ 3 u)
    {M δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hM : ∀ z ∈ closedBall (0 : Vec3) 1, |u z| ≤ M)
    (hlap : ∀ z ∈ ball (0 : Vec3) (1 + δ₀), lap3 u z = 0) :
    |d1 u 2 0| ≤ 2 * M := by
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg (u 0)) (hM 0 (mem_closedBall_self zero_le_one))
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hu1 : ContDiff ℝ 1 u := hu2.of_le one_le_two
  have hd1_cd2 : ∀ i : Fin 3, ContDiff ℝ 2 (d1 u i) :=
    fun i => contDiff_d1 (hu : ContDiff ℝ (2 + 1 : ℕ) u) i
  have h_lap_d1 : ∀ z ∈ closedBall (0 : Vec3) 1, lap3 (d1 u 2) z = 0 := by
    intro z hz
    have hcomm_i : ∀ i : Fin 3, d2 (d1 u 2) i z = d1 (d2 u i) 2 z := by
      intro i
      unfold d2
      have hfn : d1 (d1 u 2) i = d1 (d1 u i) 2 := funext (comm_d1 hu2 2 i)
      rw [hfn]
      exact comm_d1 (hd1_cd2 i) 2 i z
    unfold lap3
    rw [hcomm_i 0, hcomm_i 1, hcomm_i 2]
    have hd2_diff : ∀ i : Fin 3, DifferentiableAt ℝ (d2 u i) z :=
      fun i => (contDiff_d1 (hd1_cd2 i) i).differentiable one_ne_zero z
    have hsum_fd : d1 (d2 u 0) 2 z + d1 (d2 u 1) 2 z + d1 (d2 u 2) 2 z =
        (fderiv ℝ (lap3 u) z) (basisVec 2) := by
      have hlap_fn : lap3 u = (d2 u 0 + d2 u 1) + d2 u 2 := rfl
      rw [hlap_fn]
      unfold d1
      have hfd := (((hd2_diff 0).hasFDerivAt.add (hd2_diff 1).hasFDerivAt).add
        (hd2_diff 2).hasFDerivAt).fderiv
      rw [hfd]
      simp
    rw [hsum_fd]
    have hz_ball : z ∈ ball (0 : Vec3) (1 + δ₀) := by
      rw [mem_closedBall] at hz
      rw [mem_ball]
      linarith
    have hev : lap3 u =ᶠ[𝓝 z] (fun _ => (0 : ℝ)) := by
      filter_upwards [isOpen_ball.mem_nhds hz_ball] with y hy
      exact hlap y hy
    rw [hev.fderiv_eq, (hasFDerivAt_const (0 : ℝ) z).fderiv]
    simp
  have hmv := ball_mean_value (hd1_cd2 2) h_lap_d1
  have hd1_emb_cont : Continuous (fun p : P3 => d1 u 2 (emb3 p)) :=
    (hd1_cd2 2).continuous.comp continuous_emb3
  have hflux : (∫ p in B3, d1 u 2 (emb3 p) ∂μ3) =
      ∫ q in D2, (u (emb3 (q, chordR q)) - u (emb3 (q, -chordR q))) ∂μ2 := by
    rw [setIntegral_B3_eq_D2_chord hd1_emb_cont]
    refine setIntegral_congr_fun isOpen_D2.measurableSet fun q _ => ?_
    have hu_diff : Differentiable ℝ u := hu1.differentiable one_ne_zero
    have hderiv : ∀ s ∈ uIcc (-chordR q) (chordR q),
        HasDerivAt (fun t : ℝ => u (emb3 (q, t))) (d1 u 2 (emb3 (q, s))) s :=
      fun s _ => (hu_diff (emb3 (q, s))).hasFDerivAt.comp_hasDerivAt s
        (hasDerivAt_emb3_last q s)
    have hint_s : IntervalIntegrable (fun s : ℝ => d1 u 2 (emb3 (q, s)))
        volume (-chordR q) (chordR q) :=
      (hd1_emb_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_s
  rw [hflux] at hmv
  have hcap_le : ∀ q ∈ D2, |u (emb3 (q, chordR q)) - u (emb3 (q, -chordR q))| ≤ 2 * M := by
    intro q hq
    have hpos : 0 < 1 - q.1 ^ 2 - q.2 ^ 2 := by have h : q.1 ^ 2 + q.2 ^ 2 < 1 := hq; linarith
    have hL_sq : chordR q ^ 2 = 1 - q.1 ^ 2 - q.2 ^ 2 := Real.sq_sqrt hpos.le
    have hm_pos : emb3 (q, chordR q) ∈ closedBall (0 : Vec3) 1 := by
      rw [mem_closedBall, dist_zero_right]
      have hsq : ‖emb3 (q, chordR q)‖ ^ 2 = 1 := by rw [norm_emb3_sq]; linarith
      nlinarith [norm_nonneg (emb3 (q, chordR q))]
    have hm_neg : emb3 (q, -chordR q) ∈ closedBall (0 : Vec3) 1 := by
      rw [mem_closedBall, dist_zero_right]
      have hsq : ‖emb3 (q, -chordR q)‖ ^ 2 = 1 := by rw [norm_emb3_sq]; nlinarith
      nlinarith [norm_nonneg (emb3 (q, -chordR q))]
    exact (abs_sub _ _).trans (by linarith [hM _ hm_pos, hM _ hm_neg])
  have habs_int : |∫ q in D2, (u (emb3 (q, chordR q)) - u (emb3 (q, -chordR q))) ∂μ2| ≤
      2 * M * μ2.real D2 := by
    rw [← Real.norm_eq_abs]
    have hle := norm_integral_le_of_norm_le (μ := μ2.restrict D2) (integrable_const (2 * M))
      (by
        filter_upwards [ae_restrict_mem isOpen_D2.measurableSet] with q hq
        rw [Real.norm_eq_abs]
        exact hcap_le q hq)
    simpa [Measure.real, mul_comm] using hle
  rcases area_D2_pos_and_le_vol_B3 with ⟨hD2_pos, hD2_le_B3⟩
  have hB3_pos : 0 < μ3.real B3 := lt_of_lt_of_le hD2_pos hD2_le_B3
  have hprod_le : μ3.real B3 * |d1 u 2 0| ≤ μ3.real B3 * (2 * M) := by
    calc
      μ3.real B3 * |d1 u 2 0| = |μ3.real B3 * d1 u 2 0| := by
        rw [abs_mul, abs_of_pos hB3_pos]
      _ = |∫ q in D2, (u (emb3 (q, chordR q)) - u (emb3 (q, -chordR q))) ∂μ2| := by rw [← hmv]
      _ ≤ 2 * M * μ2.real D2 := habs_int
      _ ≤ 2 * M * μ3.real B3 := mul_le_mul_of_nonneg_left hD2_le_B3 (by positivity)
      _ = μ3.real B3 * (2 * M) := by ring
  exact le_of_mul_le_mul_left hprod_le hB3_pos

end HarmonicMeanValue
end
