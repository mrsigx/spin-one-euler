import C1EulerLiouville.ExpBlocks
open scoped InnerProductSpace
namespace RealJordan3x3

/-- Two-dimensional Cayley–Hamilton in the form used to differentiate the metric. -/
theorem plane_cayley (M : Vec2 →L[ℝ] Vec2) (v : Vec2) :
    M (M v) - (LinearMap.trace ℝ Vec2 M.toLinearMap) • M v +
      LinearMap.det M.toLinearMap • v = 0 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have cp := Matrix.charpoly_fin_two (LinearMap.toMatrix b b M.toLinearMap)
  rw [LinearMap.charpoly_toMatrix, LinearMap.det_toMatrix, ← LinearMap.trace_eq_matrix_trace] at cp
  have hc := M.toLinearMap.aeval_self_charpoly
  rw [cp, map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
    Polynomial.aeval_C] at hc
  have hv := congrArg (fun A : Vec2 →ₗ[ℝ] Vec2 => A v) hc
  simpa [Algebra.algebraMap_eq_smul_one, Module.End.mul_apply, pow_two] using hv

/-- Euclidean coordinates realizing the norm of the graph of
v ↦ (Cv, √d v); positivity of d makes this graph a two-dimensional subspace. -/
theorem graph_coordinates (C : Vec2 →L[ℝ] Vec2) {d : ℝ} (hd : 0 < d) :
    ∃ e : Vec2 ≃L[ℝ] Vec2, ∀ v : Vec2, ‖e v‖ ^ 2 = ‖C v‖ ^ 2 + d * ‖v‖ ^ 2 := by
  let R := WithLp 2 (Vec2 × Vec2)
  let J : Vec2 →L[ℝ] R :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ Vec2 Vec2).symm.toContinuousLinearMap.comp
      (C.prod (Real.sqrt d • ContinuousLinearMap.id ℝ Vec2))
  have hinj : Function.Injective J := by
    intro x y hxy
    have h := congrArg (fun z : R => z.snd) hxy
    change Real.sqrt d • x = Real.sqrt d • y at h
    exact (smul_right_injective _ (Real.sqrt_pos.mpr hd).ne') h
  let e₀ := (LinearEquiv.ofInjective J.toLinearMap hinj).toContinuousLinearEquiv
  have hfin : Module.finrank ℝ J.toLinearMap.range = 2 := by
    rw [LinearMap.finrank_range_of_inj hinj]; simp
  let b := (stdOrthonormalBasis ℝ J.toLinearMap.range).reindex (finCongr hfin)
  let e := e₀.trans b.repr.toContinuousLinearEquiv
  refine ⟨e, fun v => ?_⟩
  have hnorm : ‖e v‖ = ‖J v‖ := b.repr.norm_map (e₀ v)
  rw [hnorm, WithLp.prod_norm_sq_eq_of_L2]
  change ‖C v‖ ^ 2 + ‖Real.sqrt d • v‖ ^ 2 = _
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hd.le]

/-- When the trace is negative and the determinant positive, the backward
time-one map expands in a Euclidean coordinate system given by a Lyapunov form. -/
theorem planar_stable_exp (M : Vec2 →L[ℝ] Vec2)
    (ht : LinearMap.trace ℝ Vec2 M.toLinearMap < 0)
    (hd : 0 < LinearMap.det M.toLinearMap) :
    ∃ (e : Vec2 ≃L[ℝ] Vec2) (μ : ℝ), 1 < μ ∧
      ∀ v : Vec2, μ * ‖e v‖ ≤ ‖e (NormedSpace.exp (-M) v)‖ := by
  let t := LinearMap.trace ℝ Vec2 M.toLinearMap
  let d := LinearMap.det M.toLinearMap
  let C := M - t • ContinuousLinearMap.id ℝ Vec2
  let g := fun y : Vec2 => ‖C y‖ ^ 2 + d * ‖y‖ ^ 2
  let B := ‖C‖ ^ 2 + d
  have hB : 0 < B := add_pos_of_nonneg_of_pos (sq_nonneg _) hd
  let a := (-d * t) / B
  have ha : 0 < a := div_pos (mul_pos_of_neg_of_neg (neg_lt_zero.mpr hd) ht) hB
  obtain ⟨e, he⟩ := graph_coordinates C hd
  refine ⟨e, Real.exp a, Real.one_lt_exp_iff.mpr ha, ?_⟩
  have hCM (y : Vec2) : C (M y) = -(d • y) := by
    change M (M y) - t • M y = _
    exact eq_neg_of_add_eq_zero_left (plane_cayley M y)
  have hbound (y : Vec2) : a * g y ≤ (-d * t) * ‖y‖ ^ 2 := by
    have hsq := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2
      (C.le_opNorm y)
    rw [mul_pow] at hsq
    have hg : g y ≤ B * ‖y‖ ^ 2 := by dsimp [g, B]; linarith
    calc
      a * g y ≤ a * (B * ‖y‖ ^ 2) := mul_le_mul_of_nonneg_left hg ha.le
      _ = (-d * t) * ‖y‖ ^ 2 := by rw [← mul_assoc, div_mul_cancel₀ _ hB.ne']
  intro v
  let z := fun s : ℝ => NormedSpace.exp (s • (-M)) v
  have hz (s : ℝ) : HasDerivAt z (-M (z s)) s :=
    (ContinuousLinearMap.apply ℝ Vec2 v).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_exp_smul_const' (-M) s)
  have hg' (s : ℝ) : HasDerivAt (fun u => g (z u)) ((-2*d*t) * ‖z s‖ ^ 2) s := by
    have hCz := C.hasFDerivAt.comp_hasDerivAt s (hz s)
    have hCz' : HasDerivAt (fun u => C (z u)) (d • z s) s := by
      apply hCz.congr_deriv
      rw [map_neg, hCM, neg_neg]
    apply (hCz'.norm_sq.add ((hz s).norm_sq.const_mul d)).congr_deriv
    simp only [real_inner_smul_right, inner_neg_right]
    change 2 * (d * inner ℝ (M (z s) - t • z s) (z s)) +
      d * (2 * -inner ℝ (z s) (M (z s))) = _
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      real_inner_comm (M (z s)) (z s)]
    ring
  let F := fun s : ℝ => Real.exp ((-2*a) * s) * g (z s)
  have hF (s : ℝ) := (((hasDerivAt_id s).const_mul (-2*a)).exp).mul (hg' s)
  have hmono : Monotone F := by
    apply monotone_of_deriv_nonneg
    · exact fun s => (hF s).differentiableAt
    · intro s
      rw [(show HasDerivAt F _ s from hF s).deriv]
      dsimp only [id_eq]
      have H := hbound (z s)
      have H' : 0 ≤ (-2*a)*g (z s) + (-2*d*t)*‖z s‖^2 := by linarith
      rw [mul_one, mul_assoc, ←mul_add]
      exact mul_nonneg (Real.exp_pos _).le H'
  have h01 := hmono (show (0 : ℝ) ≤ 1 by norm_num)
  change Real.exp ((-2*a) * 0) * g (NormedSpace.exp ((0 : ℝ) • (-M)) v) ≤
    Real.exp ((-2*a) * 1) * g (NormedSpace.exp ((1 : ℝ) • (-M)) v) at h01
  have h0 : (0 : ℝ) • (-M) = 0 := by ext x i; simp
  rw [h0, NormedSpace.exp_zero] at h01
  simp only [mul_zero, Real.exp_zero, one_mul,
    mul_one, one_smul] at h01
  apply (sq_le_sq₀ (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) (norm_nonneg _)).mp
  rw [mul_pow, he, he]
  change (Real.exp a)^2 * g v ≤ g (NormedSpace.exp (-M) v)
  have hh := mul_le_mul_of_nonneg_left h01 (Real.exp_pos (2*a)).le
  rw [←mul_assoc, ←Real.exp_add, show 2*a + -2*a = 0 by ring, Real.exp_zero, one_mul] at hh
  rwa [pow_two, ←Real.exp_add, ←two_mul]

end RealJordan3x3
