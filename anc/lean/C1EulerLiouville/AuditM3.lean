-- Mechanically generated from FROZEN-SIGNATURES.json by scripts/audit_lean.py
import C1EulerLiouville.Main

open scoped InnerProductSpace Matrix

noncomputable section

example :
    radialAtTop = Filter.cocompact Vec3 :=
  @radialAtTop_eq_cocompact
#print axioms radialAtTop_eq_cocompact

example {V : Vec3 → Vec3} :
    Sublinear V ↔ ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ x : Vec3, R ≤ ‖x‖ → ‖V x‖ ≤ ε * ‖x‖ :=
  @sublinear_iff_forall_eps V
#print axioms sublinear_iff_forall_eps

example {V : Vec3 → Vec3} :
    Sublinear V ↔ Filter.Tendsto (fun x : Vec3 => ‖V x‖ / ‖x‖) radialAtTop (nhds 0) :=
  @sublinear_iff_tendsto_div_norm V
#print axioms sublinear_iff_tendsto_div_norm

example {p : ℝ} (hp : 0 < p) {V : Vec3 → Vec3} :
    InLorentzWeak p V ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t →
    MeasureTheory.volume {x : Vec3 | t ≤ ‖V x‖} ≤ ENNReal.ofReal (C / t ^ p) :=
  @inLorentzWeak_iff_nonstrict p hp V
#print axioms inLorentzWeak_iff_nonstrict

example {b : ℝ} {V : Vec3 → Vec3} {p : Vec3} :
    IsBadEquilibrium b V p ↔ drift b V p = 0 ∧
    ∃ i : Fin 3, 3 * b < (isHermitian_symPart (jac (drift b V) p)).eigenvalues i :=
  @isBadEquilibrium_iff_max_eig b V p
#print axioms isBadEquilibrium_iff_max_eig

example (A : Mat3) :
    axialVec A = 0 ↔ A = Aᵀ :=
  @axialVec_eq_zero_iff_symmetric A
#print axioms axialVec_eq_zero_iff_symmetric

example (b : ℝ) (V : Vec3 → Vec3) (p : Vec3) :
    axialVec (jac (drift b V) p) = curl3 V p :=
  @axialVec_jac_drift b V p
#print axioms axialVec_jac_drift

example {B : Vec3 → Vec3} (hB : ContDiff ℝ 1 B) (flow : CompleteC1Flow B) {p : Vec3} (hp : B p = 0) :
    ∀ t : ℝ, flow.Φ t p = p :=
  @flow_eq_self_of_drift_eq_zero B hB flow p hp
#print axioms flow_eq_self_of_drift_eq_zero

example {B : Vec3 → Vec3} (hB : ContDiff ℝ 1 B) (flow : CompleteC1Flow B) {p : Vec3} (hp : B p = 0) :
    fderiv ℝ (flow.Φ (-1)) p = NormedSpace.exp (-(fderiv ℝ B p)) :=
  @fderiv_flow_neg_one_at_eq_exp B hB flow p hp
#print axioms fderiv_flow_neg_one_at_eq_exp

example {a b : ℝ} {V : Vec3 → Vec3} {P : Vec3 → ℝ} (hV : ContDiff ℝ 1 V) (flow : CompleteC1Flow (drift b V)) (hcw : C1CauchyWeber a b V P flow) {p : Vec3} (hp : drift b V p = 0) :
    (fderiv ℝ (drift b V) p) (curl3 V p) = (a + 2 * b) • curl3 V p :=
  @drift_jac_curl_at_eq a b V P hV flow hcw p hp
#print axioms drift_jac_curl_at_eq

example {a b : ℝ} {V : Vec3 → Vec3} {P : Vec3 → ℝ} {x : Vec3} (hV : DifferentiableAt ℝ V x) (hP : DifferentiableAt ℝ P x) :
    grad3 (driftHead a b V P) x =
      cross3 (drift b V x) (curl3 V x) - (a - b) • drift b V x + momRes a b V P x :=
  @drift_head_grad_with_residual a b V P x hV hP
#print axioms drift_head_grad_with_residual

example {a b : ℝ} {V : Vec3 → Vec3} {P : Vec3 → ℝ} {x : Vec3} (hV : DifferentiableAt ℝ V x) (hP : DifferentiableAt ℝ P x) (hmom : momRes a b V P x = 0) :
    grad3 (driftHead a b V P) x = cross3 (drift b V x) (curl3 V x) - (a - b) • drift b V x ∧
    ⟪drift b V x, grad3 (driftHead a b V P) x⟫_ℝ = -(a - b) * ‖drift b V x‖ ^ 2 :=
  @drift_head_gradient_identity a b V P x hV hP hmom
#print axioms drift_head_gradient_identity

example {a b : ℝ} (hc : 0 < a + b) (V : Vec3 → Vec3) (P : Vec3 → ℝ) :
    ((b < a ∧ 0 < b) ↔ (0 < b / (a + b) ∧ b / (a + b) < (1 / 2 : ℝ))) ∧
    (ProfileSolution a b V P ↔
      LiuNormalizedSolution (b / (a + b)) ((a + b)⁻¹ • V) (((a + b) ^ 2)⁻¹ • P)) :=
  @liu_normalization_equiv a b hc V P
#print axioms liu_normalization_equiv

example :
    ∃ (V : Vec3 → Vec3) (P : Vec3 → ℝ) (x_pos x_neg : Vec3),
      ProfileSolution (5 / 9 : ℝ) (4 / 9 : ℝ) V P ∧
      0 < ⟪drift (4 / 9 : ℝ) V x_pos, grad3 (unmodifiedHead V P) x_pos⟫_ℝ ∧
      ⟪drift (4 / 9 : ℝ) V x_neg, grad3 (unmodifiedHead V P) x_neg⟫_ℝ < 0 :=
  @unmodified_head_counterexample
#print axioms unmodified_head_counterexample

example :
    ((-1 / 10 : ℝ) + (11 / 10 : ℝ) = 1) ∧
    ((-1 / 10 : ℝ) - (11 / 10 : ℝ) = -(6 / 5 : ℝ)) ∧
    ¬((0 : ℝ) < (11 / 10 : ℝ) ∧ (11 / 10 : ℝ) < (-1 / 10 : ℝ)) :=
  @elgindi_outside_scope
#print axioms elgindi_outside_scope

example {a b : ℝ} (hb : 0 < b) (hab : b < a) :
    Matrix.trace (H0_lin a b) = 0 ∧
    (H0_lin a b ^ 2 + (a + b) • H0_lin a b =
      Matrix.diagonal ![-a * b, -a * b, 2 * (a + b) ^ 2]) ∧
    ProfileSolution a b (V_lin a b) (P_lin a b) ∧
    (∀ x : Vec3, curl3 (V_lin a b) x = -e3) ∧
    (D0_lin a b *ᵥ toFun3 (-e3) = (a + 2 * b) • toFun3 (-e3)) ∧
    (∀ p : Vec3, drift b (V_lin a b) p = 0 ↔ p 1 = 0 ∧ p 2 = 0) ∧
    (∀ p : Vec3, drift b (V_lin a b) p = 0 → IsBadEquilibrium b (V_lin a b) p) ∧
    cof3 (D0_lin a b) 1 0 = -(a + 2 * b) ∧
    (∀ x : Vec3, driftHead a b (V_lin a b) (P_lin a b) x =
      (1 / 2 : ℝ) * ((1 + (a - b) ^ 2) * (x 1) ^ 2 - (a - b) * (a + 2 * b) * (x 2) ^ 2)) :=
  @linear_control_all_ab a b hb hab
#print axioms linear_control_all_ab

example {a b : ℝ} (hb : 0 < b) (hab : b < a) (x : Vec3) :
    z_lin a b x 0 = x ∧
    (∀ t : ℝ, HasDerivAt (z_lin a b x) (-drift b (V_lin a b) (z_lin a b x t)) t) ∧
    (∀ flow : CompleteC1Flow (drift b (V_lin a b)), ∀ t : ℝ, backwardOrbit flow x t = z_lin a b x t) ∧
    (Bornology.IsBounded (z_lin a b x '' Set.Ici 0) ↔ x 1 = 0) :=
  @linear_control_bounded_backward_iff a b hb hab x
#print axioms linear_control_bounded_backward_iff

example :
    ProfileSolution (5 / 9 : ℝ) (4 / 9 : ℝ) (V_lin (5 / 9) (4 / 9)) (P_lin (5 / 9) (4 / 9)) ∧
    (H0_lin (5 / 9) (4 / 9) ^ 2 + H0_lin (5 / 9) (4 / 9) =
      Matrix.diagonal ![-(20 / 81 : ℝ), -(20 / 81 : ℝ), 2]) ∧
    cof3 (D0_lin (5 / 9) (4 / 9)) 1 0 = -(13 / 9 : ℝ) ∧
    (∀ x : Vec3, driftHead (5 / 9) (4 / 9) (V_lin (5 / 9) (4 / 9)) (P_lin (5 / 9) (4 / 9)) x =
      (1 / 2 : ℝ) * ((82 / 81 : ℝ) * (x 1) ^ 2 - (13 / 81 : ℝ) * (x 2) ^ 2)) :=
  @linear_control_5_9_4_9
#print axioms linear_control_5_9_4_9

example (D : Mat3) (u v : Vec3) :
    Dᵀ * cof3 D = (Matrix.det D) • (1 : Mat3) ∧
    cross3 (ofFun3 (D *ᵥ toFun3 u)) (ofFun3 (D *ᵥ toFun3 v)) =
      ofFun3 (cof3 D *ᵥ toFun3 (cross3 u v)) :=
  @cofactor_transpose_and_cross D u v
#print axioms cofactor_transpose_and_cross

example :
    ((5 / 9 : ℝ) - (4 / 9 : ℝ) = (1 / 9 : ℝ)) ∧
    (3 * (4 / 9 : ℝ) = (4 / 3 : ℝ)) ∧
    ((5 / 9 : ℝ) + 2 * (4 / 9 : ℝ) = (13 / 9 : ℝ)) ∧
    ((5 / 9 : ℝ) + (4 / 9 : ℝ) = 1) ∧
    ((4 / 9 : ℝ) / ((5 / 9 : ℝ) + (4 / 9 : ℝ)) = (4 / 9 : ℝ)) :=
  @suite7_check_7_1_universal
#print axioms suite7_check_7_1_universal

example {a b : ℝ} (hb : 0 < b) (hab : b < a) :
    Matrix.trace (H0_lin a b) = 0 ∧
    (H0_lin a b ^ 2 + (a + b) • H0_lin a b).IsSymm :=
  @suite7_check_7_2_universal a b hb hab
#print axioms suite7_check_7_2_universal

example :
    cof3 (D0_lin (5 / 9) (4 / 9)) 1 0 = -(13 / 9 : ℝ) ∧
    (∀ x : Vec3, curl3 (V_lin (5 / 9) (4 / 9)) x = -e3) :=
  @suite7_check_7_2_concrete_5_9_4_9
#print axioms suite7_check_7_2_concrete_5_9_4_9

example {a b : ℝ} (hb : 0 < b) (hab : b < a) :
    cof3 (D0_lin a b) 1 0 = -(a + 2 * b) ∧
    cof3 (D0_lin (5 / 9) (4 / 9)) 1 0 = -(13 / 9 : ℝ) :=
  @suite7_check_7_2b_universal_and_concrete a b hb hab
#print axioms suite7_check_7_2b_universal_and_concrete

example :
    (∀ (D : Mat3) (u v : Vec3), Dᵀ * cof3 D = (Matrix.det D) • (1 : Mat3) ∧
      cross3 (ofFun3 (D *ᵥ toFun3 u)) (ofFun3 (D *ᵥ toFun3 v)) =
        ofFun3 (cof3 D *ᵥ toFun3 (cross3 u v))) ∧
    Matrix.det ((2 : ℝ) • (1 : Mat3)) = 8 ∧
    cof3 ((2 : ℝ) • (1 : Mat3)) ≠ (((2 : ℝ) • (1 : Mat3))⁻¹)ᵀ :=
  @suite7_check_7_3_cofactor_and_neg_control
#print axioms suite7_check_7_3_cofactor_and_neg_control

example {b : ℝ} (hb : 0 < b) {V : Vec3 → Vec3} (hV : ContDiff ℝ 1 V) (hsub : Sublinear V) (flow : CompleteC1Flow (drift b V)) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ x : Vec3,
      (∃ T : ℝ, 0 ≤ T ∧ ∀ t : ℝ, T ≤ t → backwardOrbit flow x t ∈ Metric.closedBall 0 R₀) ∧
      (backwardOmegaLimitSet flow x).Nonempty ∧
      IsCompact (backwardOmegaLimitSet flow x) ∧
      IsConnected (backwardOmegaLimitSet flow x) ∧
      Filter.Tendsto (fun t => Metric.infDist (backwardOrbit flow x t) (backwardOmegaLimitSet flow x))
        Filter.atTop (nhds 0) :=
  @backward_confinement_and_omega_limit b hb V hV hsub flow
#print axioms backward_confinement_and_omega_limit

example {a b : ℝ} (hb : 0 < b) (hab : b < a) {V : Vec3 → Vec3} {P : Vec3 → ℝ} (hsol : ProfileSolution a b V P) (hsub : Sublinear V) (flow : CompleteC1Flow (drift b V)) (x : Vec3) :
    ∃ L : ℝ,
      Monotone (fun t => driftHead a b V P (backwardOrbit flow x t)) ∧
      (∀ t : ℝ, 0 ≤ t → HasDerivAt (fun s => driftHead a b V P (backwardOrbit flow x s))
        ((a - b) * ‖drift b V (backwardOrbit flow x t)‖ ^ 2) t) ∧
      Filter.Tendsto (fun t => driftHead a b V P (backwardOrbit flow x t)) Filter.atTop (nhds L) ∧
      Filter.Tendsto (fun t => drift b V (backwardOrbit flow x t)) Filter.atTop (nhds 0) ∧
      ∀ y ∈ backwardOmegaLimitSet flow x, drift b V y = 0 ∧ driftHead a b V P y = L :=
  @drift_head_monotone_and_limit_eq a b hb hab V P hsol hsub flow x
#print axioms drift_head_monotone_and_limit_eq

example {m k : ℝ} {A : Mat3} (hm : 0 < m) (hk : m < k) (htr : Matrix.trace A = m) (hbad : ∃ v : Vec3, v ≠ 0 ∧ m * ‖v‖ ^ 2 < ⟪v, ofFun3 (symPart A *ᵥ toFun3 v)⟫_ℝ) (heig : A *ᵥ toFun3 (axialVec A) = k • toFun3 (axialVec A)) :
    ∃ μ : ℂ, ((A.charpoly).map (algebraMap ℝ ℂ)).IsRoot μ ∧ μ.re < 0 :=
  @bad_matrix_neg_real_part_eigenvalue m k A hm hk htr hbad heig
#print axioms bad_matrix_neg_real_part_eigenvalue

example {m k : ℝ} {A : Mat3} (hm : 0 < m) (hk : m < k) (htr : Matrix.trace A = m) (hbad : ∃ v : Vec3, v ≠ 0 ∧ m * ‖v‖ ^ 2 < ⟪v, ofFun3 (symPart A *ᵥ toFun3 v)⟫_ℝ) (heig : A *ᵥ toFun3 (axialVec A) = k • toFun3 (axialVec A)) (hdet : Matrix.det A = 0) :
    Matrix.rank A = 2 ∧ Polynomial.rootMultiplicity 0 (A.charpoly) = 1 :=
  @bad_matrix_rank2_and_simple_zero m k A hm hk htr hbad heig hdet
#print axioms bad_matrix_rank2_and_simple_zero

example {a b : ℝ} (hb : 0 < b) (hab : b < a) {V : Vec3 → Vec3} {P : Vec3 → ℝ} (hsol : ProfileSolution a b V P) (flow : CompleteC1Flow (drift b V)) (hcw : C1CauchyWeber a b V P flow) {p : Vec3} (hp : IsBadEquilibrium b V p) :
    ∃ μ : ℂ, (((jac (drift b V) p).charpoly).map (algebraMap ℝ ℂ)).IsRoot μ ∧ μ.re < 0 :=
  @bad_eq_neg_real_part_eigenvalue a b hb hab V P hsol flow hcw p hp
#print axioms bad_eq_neg_real_part_eigenvalue

example {a b : ℝ} (hb : 0 < b) (hab : b < a) {V : Vec3 → Vec3} {P : Vec3 → ℝ} (hsol : ProfileSolution a b V P) (flow : CompleteC1Flow (drift b V)) (hcw : C1CauchyWeber a b V P flow) {p : Vec3} (hp : IsBadEquilibrium b V p) (hdet : Matrix.det (jac (drift b V) p) = 0) :
    Matrix.rank (jac (drift b V) p) = 2 ∧ Polynomial.rootMultiplicity 0 ((jac (drift b V) p).charpoly) = 1 :=
  @bad_eq_rank2_and_simple_zero a b hb hab V P hsol flow hcw p hp hdet
#print axioms bad_eq_rank2_and_simple_zero

example {a b : ℝ} (hb : 0 < b) (hab : b < a) {V : Vec3 → Vec3} {P : Vec3 → ℝ} (hsol : ProfileSolution a b V P) (hsub : Sublinear V) (flow : CompleteC1Flow (drift b V)) (hcw : C1CauchyWeber a b V P flow) (hm2 : M2PendingHypotheses b V flow) :
    MeasureTheory.volume (BadBasin V flow) = 0 ∧ ∀ x : Vec3, curl3 V x = 0 :=
  @bad_basin_measure_zero_and_curl_zero a b hb hab V P hsol hsub flow hcw hm2
#print axioms bad_basin_measure_zero_and_curl_zero

example {a b : ℝ} (hb : 0 < b) (hab : b < a) {V : Vec3 → Vec3} {P : Vec3 → ℝ} (hsol : ProfileSolution a b V P) (hsub : Sublinear V) (bridge : PaperAnalyticBridge a b V P) (hm2 : M2PendingHypotheses b V bridge.flow) :
    (∃ (v : Vec3) (C : ℝ), ∀ x : Vec3, V x = v ∧ P x = -a * ⟪v, x⟫_ℝ + C) ∧
    (Filter.Tendsto V radialAtTop (nhds 0) → ∀ x : Vec3, V x = 0) ∧
    ((∃ p : ℝ, 0 < p ∧ InLorentzWeak p V) → ∀ x : Vec3, V x = 0) :=
  @euler_c1_liouville_m1 a b hb hab V P hsol hsub bridge hm2
#print axioms euler_c1_liouville_m1

example {V : Vec3 → Vec3} {P : Vec3 → ℝ} (hsol : ProfileSolution (5 / 9 : ℝ) (4 / 9 : ℝ) V P) (htail : HasSpinOneTail V) (bridge : PaperAnalyticBridge (5 / 9 : ℝ) (4 / 9 : ℝ) V P) (hm2 : M2PendingHypotheses (4 / 9 : ℝ) V bridge.flow) :
    False :=
  @spin1_tail_exclusion_m1 V P hsol htail bridge hm2
#print axioms spin1_tail_exclusion_m1

example {a b : ℝ} (hb : 0 < b) (hab : b < a) {V : Vec3 → Vec3} {P : Vec3 → ℝ} (hsol : ProfileSolution a b V P) (hsub : Sublinear V) (flow : CompleteC1Flow (drift b V)) (hcw : C1CauchyWeber a b V P flow) :
    Rank2SingletonHypothesis b V flow :=
  @rank2_singleton_discharge a b hb hab V P hsol hsub flow hcw
#print axioms rank2_singleton_discharge

example {a b : ℝ} (hb : 0 < b) (hab : b < a) {V : Vec3 → Vec3} {P : Vec3 → ℝ} (hsol : ProfileSolution a b V P) (flow : CompleteC1Flow (drift b V)) (hcw : C1CauchyWeber a b V P flow) {p : Vec3} (hp : IsBadEquilibrium b V p) :
    AdaptedSplitting (fderiv ℝ (flow.Φ (-1)) p) :=
  @adapted_splitting_discharge a b hb hab V P hsol flow hcw p hp
#print axioms adapted_splitting_discharge

example {a b : ℝ} (hb : 0 < b) (hab : b < a) {V : Vec3 → Vec3} {P : Vec3 → ℝ} (hsol : ProfileSolution a b V P) (hsub : Sublinear V) (bridge : PaperAnalyticBridge a b V P) :
    (∃ (v : Vec3) (C : ℝ), ∀ x : Vec3, V x = v ∧ P x = -a * ⟪v, x⟫_ℝ + C) ∧
    (Filter.Tendsto V radialAtTop (nhds 0) → ∀ x : Vec3, V x = 0) ∧
    ((∃ p : ℝ, 0 < p ∧ InLorentzWeak p V) → ∀ x : Vec3, V x = 0) :=
  @euler_c1_liouville_m2 a b hb hab V P hsol hsub bridge
#print axioms euler_c1_liouville_m2

example {V : Vec3 → Vec3} {P : Vec3 → ℝ} (hsol : ProfileSolution (5 / 9 : ℝ) (4 / 9 : ℝ) V P) (htail : HasSpinOneTail V) (bridge : PaperAnalyticBridge (5 / 9 : ℝ) (4 / 9 : ℝ) V P) :
    False :=
  @spin1_tail_exclusion_m2 V P hsol htail bridge
#print axioms spin1_tail_exclusion_m2

example {b : ℝ} (hb : 0 < b) {V : Vec3 → Vec3} (hV : ContDiff ℝ 1 V) (hsub : Sublinear V) :
    CompleteC1Flow (drift b V) :=
  @build_complete_c1_flow b hb V hV hsub
#print axioms build_complete_c1_flow

example {a b : ℝ} (hb : 0 < b) (hab : b < a) {V : Vec3 → Vec3} {P : Vec3 → ℝ} (hsol : ProfileSolution a b V P) (flow : CompleteC1Flow (drift b V)) :
    C1CauchyWeber a b V P flow :=
  @build_c1_cauchy_weber a b hb hab V P hsol flow
#print axioms build_c1_cauchy_weber

example (V : Vec3 → Vec3) :
    HarmonicGradientBound V :=
  @build_harmonic_gradient_bound V
#print axioms build_harmonic_gradient_bound

example {a b : ℝ} (hb : 0 < b) (hab : b < a) {V : Vec3 → Vec3} {P : Vec3 → ℝ} (hsol : ProfileSolution a b V P) (hsub : Sublinear V) :
    (∃ (v : Vec3) (C : ℝ), ∀ x : Vec3, V x = v ∧ P x = -a * ⟪v, x⟫_ℝ + C) ∧
    (Filter.Tendsto V radialAtTop (nhds 0) → ∀ x : Vec3, V x = 0) ∧
    ((∃ p : ℝ, 0 < p ∧ InLorentzWeak p V) → ∀ x : Vec3, V x = 0) :=
  @euler_c1_liouville a b hb hab V P hsol hsub
#print axioms euler_c1_liouville

example {V : Vec3 → Vec3} {P : Vec3 → ℝ} (hsol : ProfileSolution (5 / 9 : ℝ) (4 / 9 : ℝ) V P) (htail : HasSpinOneTail V) :
    False :=
  @spin1_tail_exclusion V P hsol htail
#print axioms spin1_tail_exclusion

end
