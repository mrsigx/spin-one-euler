import C1EulerLiouville.Defs
import C1EulerLiouville.AnalyticBridge
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Function.Jacobian

open scoped InnerProductSpace Matrix NNReal ENNReal

noncomputable section

/-! ### Reusable Linear, Inner-Product, & Haar Helpers -/

theorem toFun3_ofFun3 (f : Fin 3 → ℝ) : toFun3 (ofFun3 f) = f :=
  (EuclideanSpace.equiv (Fin 3) ℝ).apply_symm_apply f

theorem ofFun3_toFun3 (v : Vec3) : ofFun3 (toFun3 v) = v :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm_apply_apply v

theorem inner_eq_dotProduct3 (u v : Vec3) : ⟪u, v⟫_ℝ = dotProduct (toFun3 u) (toFun3 v) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  rfl

theorem inner_grad3 (P : Vec3 → ℝ) (x v : Vec3) :
    ⟪grad3 P x, v⟫_ℝ = fderiv ℝ P x v := by
  unfold grad3
  exact InnerProductSpace.toDual_symm_apply

theorem toFun3_apply_clm (L : Vec3 →L[ℝ] Vec3) (v : Vec3) :
    toFun3 (L v) = fderivToMat3 L *ᵥ toFun3 v := by
  have hm := LinearMap.toMatrix_mulVec_repr stdBasis.toBasis stdBasis.toBasis L.toLinearMap v
  have hrepr : (⇑(stdBasis.toBasis.repr v) : Fin 3 → ℝ) = toFun3 v := by
    ext j
    rfl
  ext i
  have hi := congrFun hm i
  rw [← hrepr]
  exact hi.symm

theorem fderivToMat3_adjoint (L : Vec3 →L[ℝ] Vec3) :
    fderivToMat3 (ContinuousLinearMap.adjoint L) = (fderivToMat3 L)ᵀ := by
  unfold fderivToMat3
  have hadj : (ContinuousLinearMap.adjoint L).toLinearMap = LinearMap.adjoint L.toLinearMap := by
    refine (LinearMap.eq_adjoint_iff _ _).mpr ?_
    intro x y
    exact ContinuousLinearMap.adjoint_inner_left L y x
  rw [hadj, LinearMap.toMatrix_adjoint stdBasis stdBasis L.toLinearMap]
  ext i j
  simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]

theorem volume_image_equiv_symm_add_eq_zero
    {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureTheory.MeasureSpace E] [BorelSpace E] [SecondCountableTopology E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasureTheory.MeasureSpace F] [BorelSpace F] [SecondCountableTopology F]
    [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure E)]
    [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure F)]
    (equiv : Vec3 ≃L[ℝ] E × F) (p : Vec3) {s : Set (E × F)}
    (hs : ((MeasureTheory.volume : MeasureTheory.Measure E).prod
      (MeasureTheory.volume : MeasureTheory.Measure F)) s = 0) :
    MeasureTheory.volume ((fun w : E × F => equiv.symm w + p) '' s) = 0 := by
  let μ₀ : MeasureTheory.Measure (E × F) :=
    (MeasureTheory.volume : MeasureTheory.Measure E).prod (MeasureTheory.volume : MeasureTheory.Measure F)
  let μ_map : MeasureTheory.Measure (E × F) :=
    MeasureTheory.Measure.map equiv (MeasureTheory.volume : MeasureTheory.Measure Vec3)
  have : MeasureTheory.Measure.IsAddHaarMeasure μ_map :=
    equiv.isAddHaarMeasure_map (MeasureTheory.volume : MeasureTheory.Measure Vec3)
  have hscalar : μ_map = MeasureTheory.Measure.addHaarScalarFactor μ_map μ₀ • μ₀ :=
    MeasureTheory.Measure.isAddLeftInvariant_eq_smul μ_map μ₀
  have hmap_s : μ_map s = 0 := by
    rw [hscalar, MeasureTheory.Measure.smul_apply, show μ₀ s = 0 from hs, smul_zero]
  have hpre : MeasureTheory.volume (equiv ⁻¹' s) = 0 := by
    have hm := equiv.toHomeomorph.measurableEmbedding.map_apply (MeasureTheory.volume : MeasureTheory.Measure Vec3) s
    exact hm.symm.trans hmap_s
  have himg_symm : equiv.symm '' s = equiv ⁻¹' s := equiv.toEquiv.image_symm_eq_preimage s
  have himg_comp : (fun w : E × F => equiv.symm w + p) '' s = (fun v : Vec3 => v + p) '' (equiv.symm '' s) := by
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨equiv.symm w, ⟨w, hw, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨w, hw, rfl⟩
  have hadd_eq : (fun v : Vec3 => v + p) '' (equiv.symm '' s) = (fun v : Vec3 => v + (-p)) ⁻¹' (equiv.symm '' s) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      change (z + p) + (-p) ∈ equiv.symm '' s
      simpa using hz
    · intro hy
      exact ⟨y + (-p), hy, neg_add_cancel_right y p⟩
  rw [himg_comp, hadd_eq, MeasureTheory.measure_preimage_add_right, himg_symm]
  exact hpre

theorem c1_image_null {f : Vec3 → Vec3} (hf : ContDiff ℝ 1 f) {s : Set Vec3}
    (hs : MeasureTheory.volume s = 0) : MeasureTheory.volume (f '' s) = 0 :=
  MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    MeasureTheory.volume (hf.differentiable one_ne_zero).differentiableOn hs

/-! ### Frozen Exports 1–7: Defs Equivalence Lemmas -/

theorem radialAtTop_eq_cocompact : radialAtTop = Filter.cocompact Vec3 := by
  unfold radialAtTop
  rw [comap_norm_atTop, Metric.cobounded_eq_cocompact]

theorem sublinear_iff_forall_eps {V : Vec3 → Vec3} :
    Sublinear V ↔ ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ x : Vec3, R ≤ ‖x‖ → ‖V x‖ ≤ ε * ‖x‖ := by
  unfold Sublinear radialAtTop
  rw [Asymptotics.isLittleO_iff]
  constructor
  · intro h ε hε
    have hev := h hε
    rw [Filter.Eventually, Filter.mem_comap] at hev
    rcases hev with ⟨S, hS, hsub⟩
    rw [Filter.mem_atTop_sets] at hS
    rcases hS with ⟨R₀, hR₀⟩
    refine ⟨max R₀ 1, by positivity, fun x hx => ?_⟩
    have hxS : ‖x‖ ∈ S := hR₀ ‖x‖ (le_trans (le_max_left R₀ 1) hx)
    have hle := hsub hxS
    simpa [Real.norm_of_nonneg (norm_nonneg x)] using hle
  · intro h ε hε
    rcases h ε hε with ⟨R, _, hR⟩
    rw [Filter.Eventually, Filter.mem_comap]
    refine ⟨Set.Ici R, Filter.Ici_mem_atTop R, fun x hx => ?_⟩
    have hle := hR x hx
    simpa [Real.norm_of_nonneg (norm_nonneg x)] using hle

theorem sublinear_iff_tendsto_div_norm {V : Vec3 → Vec3} :
    Sublinear V ↔ Filter.Tendsto (fun x : Vec3 => ‖V x‖ / ‖x‖) radialAtTop (nhds 0) := by
  unfold Sublinear
  rw [← Asymptotics.isLittleO_norm_left]
  refine Asymptotics.isLittleO_iff_tendsto' ?_
  unfold radialAtTop
  rw [Filter.Eventually, Filter.mem_comap]
  refine ⟨Set.Ici (1 : ℝ), Filter.Ici_mem_atTop 1, fun x hx h0 => ?_⟩
  have h1 : (1 : ℝ) ≤ ‖x‖ := hx
  linarith

theorem inLorentzWeak_iff_nonstrict {p : ℝ} (hp : 0 < p) {V : Vec3 → Vec3} :
    InLorentzWeak p V ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t →
      MeasureTheory.volume {x : Vec3 | t ≤ ‖V x‖} ≤ ENNReal.ofReal (C / t ^ p) := by
  let _ := hp
  unfold InLorentzWeak
  constructor
  · rintro ⟨C, hC, hstrict⟩
    refine ⟨C * (2 : ℝ) ^ p, by positivity, fun t ht => ?_⟩
    have ht2 : 0 < t / 2 := half_pos ht
    have hmono : {x : Vec3 | t ≤ ‖V x‖} ⊆ {x : Vec3 | t / 2 < ‖V x‖} := by
      intro x hx
      dsimp at hx ⊢
      linarith
    calc
      MeasureTheory.volume {x : Vec3 | t ≤ ‖V x‖}
          ≤ MeasureTheory.volume {x : Vec3 | t / 2 < ‖V x‖} := MeasureTheory.measure_mono hmono
      _ ≤ ENNReal.ofReal (C / (t / 2) ^ p) := hstrict (t / 2) ht2
      _ = ENNReal.ofReal ((C * (2 : ℝ) ^ p) / t ^ p) := by
        congr 1
        rw [Real.div_rpow ht.le (by norm_num : (0 : ℝ) ≤ 2) p, div_div_eq_mul_div]
  · rintro ⟨C, hC, hnonstrict⟩
    refine ⟨C, hC, fun t ht => ?_⟩
    have hmono : {x : Vec3 | t < ‖V x‖} ⊆ {x : Vec3 | t ≤ ‖V x‖} :=
      fun _ (hx : t < ‖V _‖) => le_of_lt hx
    exact (MeasureTheory.measure_mono hmono).trans (hnonstrict t ht)

theorem isBadEquilibrium_iff_max_eig {b : ℝ} {V : Vec3 → Vec3} {p : Vec3} :
    IsBadEquilibrium b V p ↔ drift b V p = 0 ∧
      ∃ i : Fin 3, 3 * b < (isHermitian_symPart (jac (drift b V) p)).eigenvalues i := by
  unfold IsBadEquilibrium
  refine and_congr_right fun _ => ?_
  set S : Mat3 := symPart (jac (drift b V) p)
  set hS : S.IsHermitian := isHermitian_symPart (jac (drift b V) p)
  let ub : OrthonormalBasis (Fin 3) ℝ Vec3 := hS.eigenvectorBasis
  have hmul_ub : ∀ i : Fin 3, ofFun3 (S *ᵥ toFun3 (ub i)) = (hS.eigenvalues i) • ub i := by
    intro i
    have hm := hS.mulVec_eigenvectorBasis i
    have htf : toFun3 (ub i) = ⇑(ub i) := rfl
    rw [htf, hm]
    ext j
    rfl
  constructor
  · rintro ⟨v, hv_ne, hv_gt⟩
    by_contra! hall
    have hexp : v = ∑ i : Fin 3, ⟪ub i, v⟫_ℝ • ub i := (ub.sum_repr' v).symm
    have hSv : ofFun3 (S *ᵥ toFun3 v) = ∑ i : Fin 3, (⟪ub i, v⟫_ℝ * hS.eigenvalues i) • ub i := by
      have htf_lin : toFun3 v = ∑ i : Fin 3, ⟪ub i, v⟫_ℝ • toFun3 (ub i) := by
        conv_lhs => rw [hexp]
        simp [toFun3, map_sum, map_smul]
      rw [htf_lin, Matrix.mulVec_sum]
      unfold ofFun3
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mulVec_smul, map_smul]
      change ⟪ub i, v⟫_ℝ • ofFun3 (S *ᵥ toFun3 (ub i)) = _
      rw [hmul_ub i, smul_smul]
    have hortho : ∀ i j : Fin 3, ⟪ub i, ub j⟫_ℝ = if i = j then 1 else 0 := by
      intro i j
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, real_inner_self_eq_norm_sq, ub.orthonormal.1 i, one_pow]
      · rw [if_neg hij, ub.orthonormal.2 hij]
    have hnorm_sq : ‖v‖ ^ 2 = ∑ i : Fin 3, (⟪ub i, v⟫_ℝ) ^ 2 := by
      have hp := ub.sum_sq_norm_inner_right v
      rw [← hp]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Real.norm_eq_abs, sq_abs]
    have hquad : ⟪v, ofFun3 (S *ᵥ toFun3 v)⟫_ℝ = ∑ i : Fin 3, hS.eigenvalues i * (⟪ub i, v⟫_ℝ) ^ 2 := by
      rw [hSv]
      conv_lhs => rw [hexp]
      simp [inner_sum, sum_inner, inner_smul_left, inner_smul_right, hortho]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have hle : ∑ i : Fin 3, hS.eigenvalues i * (⟪ub i, v⟫_ℝ) ^ 2 ≤
        ∑ i : Fin 3, (3 * b) * (⟪ub i, v⟫_ℝ) ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      exact mul_le_mul_of_nonneg_right (hall i) (sq_nonneg _)
    rw [← Finset.mul_sum, ← hnorm_sq, ← hquad] at hle
    linarith
  · rintro ⟨i, hi⟩
    refine ⟨ub i, ub.orthonormal.ne_zero i, ?_⟩
    rw [hmul_ub i, inner_smul_right, real_inner_self_eq_norm_sq, ub.orthonormal.1 i]
    linarith

theorem axialVec_eq_zero_iff_symmetric (A : Mat3) : axialVec A = 0 ↔ A = Aᵀ := by
  unfold axialVec ofFun3
  rw [ContinuousLinearEquiv.map_eq_zero_iff]
  constructor
  · intro h
    have h0 : A 2 1 - A 1 2 = 0 := congrFun h 0
    have h1 : A 0 2 - A 2 0 = 0 := congrFun h 1
    have h2 : A 1 0 - A 0 1 = 0 := congrFun h 2
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.transpose_apply] <;> linarith
  · intro h
    ext i
    have hij : ∀ r c : Fin 3, A r c = A c r := fun r c => by
      have := congrArg (fun M => M r c) h
      simpa [Matrix.transpose_apply] using this
    fin_cases i <;> simp [hij]

theorem axialVec_jac_drift (b : ℝ) (V : Vec3 → Vec3) (p : Vec3) :
    axialVec (jac (drift b V) p) = curl3 V p := by
  by_cases hV : DifferentiableAt ℝ V p
  · have hb : DifferentiableAt ℝ (fun x : Vec3 => b • x) p := differentiableAt_id.const_smul b
    have hdrift : drift b V = (fun x : Vec3 => b • x) + V := by
      ext x i
      simp [drift]
    have hf : fderiv ℝ (drift b V) p = b • ContinuousLinearMap.id ℝ Vec3 + fderiv ℝ V p := by
      rw [hdrift, fderiv_add hb hV]
      congr 1
      exact (hasFDerivAt_id p |>.const_smul b).fderiv
    have hjac : jac (drift b V) p = b • (1 : Mat3) + jac V p := by
      unfold jac fderivToMat3
      have hid_mat : LinearMap.toMatrix stdBasis.toBasis stdBasis.toBasis
          (ContinuousLinearMap.id ℝ Vec3).toLinearMap = (1 : Mat3) :=
        LinearMap.toMatrix_id stdBasis.toBasis
      rw [hf, ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
        map_add, map_smul, hid_mat]
    unfold curl3 axialVec
    rw [hjac]
    congr 1
    ext i
    fin_cases i <;> simp
  · have hnd : ¬ DifferentiableAt ℝ (drift b V) p := by
      intro hd
      apply hV
      have heq : V = drift b V - (fun x : Vec3 => b • x) := by
        ext x i
        simp [drift]
      rw [heq]
      exact hd.sub (differentiableAt_id.const_smul b)
    unfold curl3 jac fderivToMat3
    rw [fderiv_zero_of_not_differentiableAt hnd, fderiv_zero_of_not_differentiableAt hV]

/-! ### Frozen Exports 8–10: AnalyticBridge Equilibrium Links -/

theorem flow_eq_self_of_drift_eq_zero {B : Vec3 → Vec3} (hB : ContDiff ℝ 1 B)
    (flow : CompleteC1Flow B) {p : Vec3} (hp : B p = 0) : ∀ t : ℝ, flow.Φ t p = p := by
  intro t
  set R : ℝ := (sSup ((fun s => ‖flow.Φ s p‖) '' Set.Icc (-(|t| + 1)) (|t| + 1))) + ‖p‖ + 1
  have hcont_orb : Continuous (fun s : ℝ => flow.Φ s p) :=
    flow.h_cont_joint.comp (continuous_id.prodMk continuous_const)
  have hcomp : IsCompact ((fun s => ‖flow.Φ s p‖) '' Set.Icc (-(|t| + 1)) (|t| + 1)) :=
    isCompact_Icc.image hcont_orb.norm
  have hmem_ball : ∀ s ∈ Set.Ioo (-(|t| + 1)) (|t| + 1), flow.Φ s p ∈ Metric.closedBall (0 : Vec3) R := by
    intro s hs
    rw [Metric.mem_closedBall, dist_zero_right]
    have hs_mem : ‖flow.Φ s p‖ ∈ (fun u => ‖flow.Φ u p‖) '' Set.Icc (-(|t| + 1)) (|t| + 1) :=
      ⟨s, Set.Ioo_subset_Icc_self hs, rfl⟩
    have hle := le_csSup hcomp.bddAbove hs_mem
    have hp_nn : 0 ≤ ‖p‖ := norm_nonneg p
    linarith
  have hp_mem : p ∈ Metric.closedBall (0 : Vec3) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have h0_mem : ‖flow.Φ 0 p‖ ∈ (fun u => ‖flow.Φ u p‖) '' Set.Icc (-(|t| + 1)) (|t| + 1) :=
      ⟨0, ⟨by linarith [abs_nonneg t], by linarith [abs_nonneg t]⟩, rfl⟩
    have hle := le_csSup hcomp.bddAbove h0_mem
    have h0_nn : 0 ≤ ‖flow.Φ 0 p‖ := norm_nonneg _
    linarith
  set S_norm : Set ℝ≥0 := (fun y : Vec3 => ‖fderiv ℝ B y‖₊) '' Metric.closedBall (0 : Vec3) R
  have hS_comp : IsCompact S_norm :=
    (isCompact_closedBall (0 : Vec3) R).image (hB.continuous_fderiv one_ne_zero).nnnorm
  set K : ℝ≥0 := sSup S_norm
  have hlip : LipschitzOnWith K B (Metric.closedBall (0 : Vec3) R) := by
    refine (convex_closedBall (0 : Vec3) R).lipschitzOnWith_of_nnnorm_fderiv_le
      (fun y _ => (hB.differentiable one_ne_zero) y) ?_
    intro y hy
    exact le_csSup hS_comp.bddAbove ⟨y, hy, rfl⟩
  have heq := ODE_solution_unique_of_mem_Icc
    (v := fun _ y => B y)
    (s := fun _ => Metric.closedBall (0 : Vec3) R)
    (K := K)
    (a := -(|t| + 1)) (b := |t| + 1) (t₀ := 0)
    (f := fun s => flow.Φ s p) (g := fun _ => p)
    (fun _ _ => hlip)
    ⟨by linarith [abs_nonneg t], by linarith [abs_nonneg t]⟩
    hcont_orb.continuousOn
    (fun s _ => flow.h_ode s p)
    hmem_ball
    continuousOn_const
    (fun s _ => by simpa [hp] using hasDerivAt_const s p)
    (fun _ _ => hp_mem)
    (flow.h_zero p)
  exact heq ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩

theorem fderiv_flow_neg_one_at_eq_exp {B : Vec3 → Vec3} (hB : ContDiff ℝ 1 B)
    (flow : CompleteC1Flow B) {p : Vec3} (hp : B p = 0) :
    fderiv ℝ (flow.Φ (-1)) p = NormedSpace.exp (-(fderiv ℝ B p)) := by
  set L : Vec3 →L[ℝ] Vec3 := fderiv ℝ B p
  have hstay : ∀ t : ℝ, flow.Φ t p = p := flow_eq_self_of_drift_eq_zero hB flow hp
  have hlip : LipschitzWith ‖L‖₊ (fun Y : Vec3 →L[ℝ] Vec3 => L.comp Y) := by
    refine LipschitzWith.of_dist_le_mul fun Y₁ Y₂ => ?_
    simpa [dist_eq_norm, ← ContinuousLinearMap.comp_sub] using L.opNorm_comp_le (Y₁ - Y₂)
  have heq : (fun t : ℝ => fderiv ℝ (flow.Φ t) p) = (fun t : ℝ => NormedSpace.exp (t • L)) := by
    refine ODE_solution_unique_univ
      (v := fun _ (Y : Vec3 →L[ℝ] Vec3) => L.comp Y)
      (s := fun _ => Set.univ)
      (K := ‖L‖₊) (t₀ := 0)
      (fun _ => hlip.lipschitzOnWith)
      (fun t => ⟨by simpa [L, hstay t] using flow.h_var_ode t p, trivial⟩)
      (fun t => ⟨by simpa [ContinuousLinearMap.mul_def] using hasDerivAt_exp_smul_const' L t, trivial⟩)
      ?_
    have hid : flow.Φ 0 = id := funext flow.h_zero
    rw [hid, fderiv_id, zero_smul, NormedSpace.exp_zero, ContinuousLinearMap.one_def]
  have h1 := congrFun heq (-1 : ℝ)
  simpa [neg_one_smul] using h1

theorem drift_jac_curl_at_eq {a b : ℝ} {V : Vec3 → Vec3} {P : Vec3 → ℝ}
    (hV : ContDiff ℝ 1 V) (flow : CompleteC1Flow (drift b V))
    (hcw : C1CauchyWeber a b V P flow) {p : Vec3} (hp : drift b V p = 0) :
    (fderiv ℝ (drift b V) p) (curl3 V p) = (a + 2 * b) • curl3 V p := by
  have hB : ContDiff ℝ 1 (drift b V) := by
    have heq : drift b V = (fun x : Vec3 => b • x) + V := by ext x i; simp [drift]
    rw [heq]
    exact (contDiff_id.const_smul b).add hV
  have hstay : ∀ t : ℝ, flow.Φ t p = p := flow_eq_self_of_drift_eq_zero hB flow hp
  set ω : Vec3 := curl3 V p
  set k : ℝ := a + 2 * b
  have heq_t : ∀ t : ℝ, (fderiv ℝ (flow.Φ t) p) ω = Real.exp (k * t) • ω := by
    intro t
    have h9 := hcw.eq9 p t
    rw [hstay t] at h9
    have h9' := congrArg (fun u : Vec3 => Real.exp (k * t) • u) h9
    have hsum : k * t + -(a + 2 * b) * t = 0 := by dsimp [k]; ring
    rw [smul_smul, ← Real.exp_add, hsum, Real.exp_zero, one_smul] at h9'
    exact h9'.symm
  have hd_lhs : HasDerivAt (fun t : ℝ => (fderiv ℝ (flow.Φ t) p) ω)
      ((fderiv ℝ (drift b V) p) ω) 0 := by
    have h_ev : HasDerivAt (fun t : ℝ => (ContinuousLinearMap.apply ℝ Vec3 ω) (fderiv ℝ (flow.Φ t) p))
        ((ContinuousLinearMap.apply ℝ Vec3 ω)
          ((fderiv ℝ (drift b V) (flow.Φ 0 p)).comp (fderiv ℝ (flow.Φ 0) p))) 0 :=
      (ContinuousLinearMap.apply ℝ Vec3 ω).hasFDerivAt.comp_hasDerivAt 0 (flow.h_var_ode 0 p)
    have hid : flow.Φ 0 = id := funext flow.h_zero
    simpa [hid] using h_ev
  have hd_rhs : HasDerivAt (fun t : ℝ => Real.exp (k * t) • ω) (k • ω) 0 := by
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (k * t)) (Real.exp (k * 0) * (k * 1)) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_mul k).exp
    simpa using hexp.smul_const ω
  have hd_lhs' : HasDerivAt (fun t : ℝ => Real.exp (k * t) • ω) ((fderiv ℝ (drift b V) p) ω) 0 :=
    hd_lhs.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => (heq_t t).symm)
  exact hd_lhs'.unique hd_rhs

end
