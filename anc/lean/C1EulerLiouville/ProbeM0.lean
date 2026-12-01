import C1EulerLiouville.Defs
import C1EulerLiouville.AnalyticBridge
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open scoped InnerProductSpace Matrix NNReal ENNReal

namespace ProbeM0

/-! ### Gate 1: Core Definitions, Bridge Structures, & Symmetry Helpers -/

theorem probe_axialVec_eq_zero_iff_symmetric (A : Mat3) : axialVec A = 0 ↔ A = Aᵀ := by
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

theorem probe_axialVec_jac_drift (b : ℝ) (V : Vec3 → Vec3) (p : Vec3) :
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

/-! ### Gate 2: ContinuousLinearMap ↔ Matrix, Adjugate, & Banach-Algebra `NormedSpace.exp` -/

theorem probe_toFun3_apply_clm (L : Vec3 →L[ℝ] Vec3) (v : Vec3) :
    toFun3 (L v) = fderivToMat3 L *ᵥ toFun3 v := by
  have hm := LinearMap.toMatrix_mulVec_repr stdBasis.toBasis stdBasis.toBasis L.toLinearMap v
  have hrepr : (⇑(stdBasis.toBasis.repr v) : Fin 3 → ℝ) = toFun3 v := by
    ext j
    rfl
  ext i
  have hi := congrFun hm i
  rw [← hrepr]
  exact hi.symm

theorem probe_fderivToMat3_adjoint (L : Vec3 →L[ℝ] Vec3) :
    fderivToMat3 (ContinuousLinearMap.adjoint L) = (fderivToMat3 L)ᵀ := by
  unfold fderivToMat3
  have hadj : (ContinuousLinearMap.adjoint L).toLinearMap = LinearMap.adjoint L.toLinearMap := by
    refine (LinearMap.eq_adjoint_iff _ _).mpr ?_
    intro x y
    exact ContinuousLinearMap.adjoint_inner_left L y x
  rw [hadj, LinearMap.toMatrix_adjoint stdBasis stdBasis L.toLinearMap]
  ext i j
  simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]

theorem probe_mul_adjugate (D : Mat3) :
    D * Matrix.adjugate D = (Matrix.det D) • (1 : Mat3) :=
  Matrix.mul_adjugate D

theorem probe_hasDerivAt_exp_clm (L : Vec3 →L[ℝ] Vec3) (t : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (s • L)) (L * NormedSpace.exp (t • L)) t :=
  hasDerivAt_exp_smul_const' L t

theorem probe_flow_eq_self_of_drift_eq_zero {B : Vec3 → Vec3} (hB : ContDiff ℝ 1 B)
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

theorem probe_fderiv_flow_neg_one_at_eq_exp {B : Vec3 → Vec3} (hB : ContDiff ℝ 1 B)
    (flow : CompleteC1Flow B) {p : Vec3} (hp : B p = 0) :
    fderiv ℝ (flow.Φ (-1)) p = NormedSpace.exp (-(fderiv ℝ B p)) := by
  set L : Vec3 →L[ℝ] Vec3 := fderiv ℝ B p
  have hstay : ∀ t : ℝ, flow.Φ t p = p := probe_flow_eq_self_of_drift_eq_zero hB flow hp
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

theorem probe_drift_jac_curl_at_eq {a b : ℝ} {V : Vec3 → Vec3} {P : Vec3 → ℝ}
    (hV : ContDiff ℝ 1 V) (flow : CompleteC1Flow (drift b V))
    (hcw : C1CauchyWeber a b V P flow) {p : Vec3} (hp : drift b V p = 0) :
    (fderiv ℝ (drift b V) p) (curl3 V p) = (a + 2 * b) • curl3 V p := by
  have hB : ContDiff ℝ 1 (drift b V) := by
    have heq : drift b V = (fun x : Vec3 => b • x) + V := by ext x i; simp [drift]
    rw [heq]
    exact (contDiff_id.const_smul b).add hV
  have hstay : ∀ t : ℝ, flow.Φ t p = p := probe_flow_eq_self_of_drift_eq_zero hB flow hp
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

/-! ### Gate 3: Riesz `grad3`, Hermitian Spectrum, Complexified `charpoly`, & `IsCoprime` -/

theorem probe_inner_grad3 (P : Vec3 → ℝ) (x v : Vec3) :
    ⟪grad3 P x, v⟫_ℝ = fderiv ℝ P x v := by
  unfold grad3
  exact InnerProductSpace.toDual_symm_apply

theorem probe_hermitian_eigenvector (A : Mat3) (j : Fin 3) :
    symPart A *ᵥ ⇑((isHermitian_symPart A).eigenvectorBasis j) =
      ((isHermitian_symPart A).eigenvalues j) • ⇑((isHermitian_symPart A).eigenvectorBasis j) :=
  (isHermitian_symPart A).mulVec_eigenvectorBasis j

theorem probe_charpoly_splits (A : Mat3) :
    Polynomial.Splits ((A.charpoly).map (algebraMap ℝ ℂ)) :=
  IsAlgClosed.splits _

theorem probe_coprime_bezout {P₁ P₂ : Polynomial ℝ} (h : IsCoprime P₁ P₂) :
    ∃ u v : Polynomial ℝ, u * P₁ + v * P₂ = 1 := h

/-! ### Gate 4: Concrete `Vec1 × Vec2` / `Vec2 × Vec1` Fubini, Haar Null-Transfer, & `C^1` Null Image -/

theorem probe_nullSingleton_vec1_vec2 :
    MeasureTheory.NullSingletonClass (MeasureTheory.volume : MeasureTheory.Measure Vec1) ∧
    MeasureTheory.NullSingletonClass (MeasureTheory.volume : MeasureTheory.Measure Vec2) :=
  ⟨inferInstance, inferInstance⟩

theorem probe_prod_apply_symm_oneTwo {s : Set (Vec1 × Vec2)} (hs : MeasurableSet s)
    (hfib : ∀ u : Vec2, (MeasureTheory.volume : MeasureTheory.Measure Vec1) {e : Vec1 | (e, u) ∈ s} = 0) :
    (MeasureTheory.volume.prod MeasureTheory.volume) s = 0 := by
  rw [MeasureTheory.Measure.prod_apply_symm hs]
  simp [show (fun u : Vec2 => (MeasureTheory.volume : MeasureTheory.Measure Vec1) ((fun e : Vec1 => (e, u)) ⁻¹' s)) = fun _ => 0 from
    funext hfib]

theorem probe_prod_apply_symm_twoOne {s : Set (Vec2 × Vec1)} (hs : MeasurableSet s)
    (hfib : ∀ u : Vec1, (MeasureTheory.volume : MeasureTheory.Measure Vec2) {e : Vec2 | (e, u) ∈ s} = 0) :
    (MeasureTheory.volume.prod MeasureTheory.volume) s = 0 := by
  rw [MeasureTheory.Measure.prod_apply_symm hs]
  simp [show (fun u : Vec1 => (MeasureTheory.volume : MeasureTheory.Measure Vec2) ((fun e : Vec2 => (e, u)) ⁻¹' s)) = fun _ => 0 from
    funext hfib]

theorem probe_volume_image_equiv_symm_add_eq_zero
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

theorem probe_haar_oneTwo (equiv : Vec3 ≃L[ℝ] Vec1 × Vec2) (p : Vec3) {s : Set (Vec1 × Vec2)}
    (hs : (MeasureTheory.volume.prod MeasureTheory.volume) s = 0) :
    MeasureTheory.volume ((fun w : Vec1 × Vec2 => equiv.symm w + p) '' s) = 0 :=
  probe_volume_image_equiv_symm_add_eq_zero equiv p hs

theorem probe_haar_twoOne (equiv : Vec3 ≃L[ℝ] Vec2 × Vec1) (p : Vec3) {s : Set (Vec2 × Vec1)}
    (hs : (MeasureTheory.volume.prod MeasureTheory.volume) s = 0) :
    MeasureTheory.volume ((fun w : Vec2 × Vec1 => equiv.symm w + p) '' s) = 0 :=
  probe_volume_image_equiv_symm_add_eq_zero equiv p hs

theorem probe_volume_univ_vec3 : MeasureTheory.volume (Set.univ : Set Vec3) = ⊤ :=
  MeasureTheory.measure_univ_of_isAddLeftInvariant _

theorem probe_c1_image_null {f : Vec3 → Vec3} (hf : ContDiff ℝ 1 f) {s : Set Vec3}
    (hs : MeasureTheory.volume s = 0) : MeasureTheory.volume (f '' s) = 0 :=
  MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    MeasureTheory.volume (hf.differentiable one_ne_zero).differentiableOn hs

/-! ### Gate 5: IFT, Convex MVT, `ContDiffBump`, Dominated Parametric `fderiv`, & Rectangle Fubini/FTC -/

theorem probe_ift_localInverse {f : Vec3 → Vec3} {f' : Vec3 ≃L[ℝ] Vec3} {a : Vec3}
    (hf : ContDiffAt ℝ 1 f a) (hf' : HasFDerivAt f (f' : Vec3 →L[ℝ] Vec3) a) :
    ContDiffAt ℝ 1 (hf.localInverse hf' one_ne_zero) (f a) ∧
    (∀ᶠ x in nhds a, hf.localInverse hf' one_ne_zero (f x) = x) :=
  ⟨hf.to_localInverse hf' one_ne_zero,
   (hf.hasStrictFDerivAt' hf' one_ne_zero).eventually_left_inverse⟩

theorem probe_convex_mvt_prod {R_map : Vec1 × Vec2 → Vec1 × Vec2} {r C : ℝ}
    (hdiff : DifferentiableOn ℝ R_map (Metric.ball (0 : Vec1 × Vec2) r))
    (hbnd : ∀ w ∈ Metric.ball (0 : Vec1 × Vec2) r, ‖fderivWithin ℝ R_map (Metric.ball 0 r) w‖ ≤ C)
    {w₁ w₂ : Vec1 × Vec2} (hw₁ : w₁ ∈ Metric.ball (0 : Vec1 × Vec2) r)
    (hw₂ : w₂ ∈ Metric.ball (0 : Vec1 × Vec2) r) :
    ‖R_map w₂ - R_map w₁‖ ≤ C * ‖w₂ - w₁‖ :=
  (convex_ball (0 : Vec1 × Vec2) r).norm_image_sub_le_of_norm_fderivWithin_le hdiff hbnd hw₁ hw₂

theorem probe_bump_vec3 :
    ∃ φ : Vec3 → ℝ, ContDiff ℝ 1 φ ∧
      (∀ x ∈ Metric.closedBall (0 : Vec3) 1, φ x = 1) ∧
      Function.support φ = Metric.ball (0 : Vec3) 2 := by
  let b : ContDiffBump (0 : Vec3) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  exact ⟨b, b.contDiff, fun x hx => b.one_of_mem_closedBall hx, b.support_eq⟩

theorem probe_parametric_fderiv {F : Vec3 → Vec3 → Vec3} {F' : Vec3 → Vec3 → Vec3 →L[ℝ] Vec3}
    {x₀ : Vec3} {s : Set Vec3} {bound : Vec3 → ℝ} (ε : ℝ) (hε : 0 < ε)
    (hs : s ∈ nhds x₀)
    (hF_meas : ∀ᶠ x in nhds x₀, MeasureTheory.AEStronglyMeasurable (F x) MeasureTheory.volume)
    (hF_int : MeasureTheory.Integrable (F x₀) MeasureTheory.volume)
    (hF'_meas : MeasureTheory.AEStronglyMeasurable (F' x₀) MeasureTheory.volume)
    (h_bound : ∀ᵐ a ∂MeasureTheory.volume, ∀ x ∈ s, ‖F' x a‖ ≤ bound a)
    (bound_integrable : MeasureTheory.Integrable bound MeasureTheory.volume)
    (h_diff : ∀ᵐ a ∂MeasureTheory.volume, ∀ x ∈ s, HasFDerivAt (F · a) (F' x a) x) :
    HasFDerivAt (fun x => ∫ a, F x a) (∫ a, F' x₀ a) x₀ := by
  let _ := ε; let _ := hε
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le hs hF_meas hF_int hF'_meas h_bound bound_integrable h_diff

theorem probe_fubini_and_ftc {f : ℝ → ℝ → ℝ} {μ ν : MeasureTheory.Measure ℝ}
    [MeasureTheory.SFinite μ] [MeasureTheory.SFinite ν]
    (hf : MeasureTheory.Integrable (Function.uncurry f) (μ.prod ν))
    {g g' : ℝ → ℝ} {a b : ℝ}
    (hg : ∀ t ∈ Set.uIcc a b, HasDerivAt g (g' t) t)
    (hg'_int : IntervalIntegrable g' MeasureTheory.volume a b) :
    (∫ x, ∫ y, f x y ∂ν ∂μ = ∫ y, ∫ x, f x y ∂μ ∂ν) ∧
    (∫ t in a..b, g' t = g b - g a) :=
  ⟨MeasureTheory.integral_integral_swap hf,
   intervalIntegral.integral_eq_sub_of_hasDerivAt hg hg'_int⟩

end ProbeM0

#print axioms isHermitian_symPart
#print axioms ProbeM0.probe_axialVec_eq_zero_iff_symmetric
#print axioms ProbeM0.probe_axialVec_jac_drift
#print axioms ProbeM0.probe_toFun3_apply_clm
#print axioms ProbeM0.probe_fderivToMat3_adjoint
#print axioms ProbeM0.probe_mul_adjugate
#print axioms ProbeM0.probe_hasDerivAt_exp_clm
#print axioms ProbeM0.probe_flow_eq_self_of_drift_eq_zero
#print axioms ProbeM0.probe_fderiv_flow_neg_one_at_eq_exp
#print axioms ProbeM0.probe_drift_jac_curl_at_eq
#print axioms ProbeM0.probe_inner_grad3
#print axioms ProbeM0.probe_hermitian_eigenvector
#print axioms ProbeM0.probe_charpoly_splits
#print axioms ProbeM0.probe_coprime_bezout
#print axioms ProbeM0.probe_nullSingleton_vec1_vec2
#print axioms ProbeM0.probe_prod_apply_symm_oneTwo
#print axioms ProbeM0.probe_prod_apply_symm_twoOne
#print axioms ProbeM0.probe_volume_image_equiv_symm_add_eq_zero
#print axioms ProbeM0.probe_haar_oneTwo
#print axioms ProbeM0.probe_haar_twoOne
#print axioms ProbeM0.probe_volume_univ_vec3
#print axioms ProbeM0.probe_c1_image_null
#print axioms ProbeM0.probe_ift_localInverse
#print axioms ProbeM0.probe_convex_mvt_prod
#print axioms ProbeM0.probe_bump_vec3
#print axioms ProbeM0.probe_parametric_fderiv
#print axioms ProbeM0.probe_fubini_and_ftc
