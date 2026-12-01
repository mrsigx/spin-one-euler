import C1EulerLiouville.MainM1
import C1EulerLiouville.Rank2Discharge
import C1EulerLiouville.AdaptedDischarge

open Filter
open scoped InnerProductSpace

noncomputable section

private def provedM2Hypotheses {a b : ℝ} (hb : 0 < b) (hab : b < a)
    {V : Vec3 → Vec3} {P : Vec3 → ℝ} (hsol : ProfileSolution a b V P) (hsub : Sublinear V)
    (bridge : PaperAnalyticBridge a b V P) : M2PendingHypotheses b V bridge.flow where
  rank2Singleton := rank2_singleton_discharge hb hab hsol hsub bridge.flow bridge.cauchyWeber
  adaptedSplitting _ hp := adapted_splitting_discharge hb hab hsol bridge.flow bridge.cauchyWeber hp

/-- The Liouville theorem assuming the paper's analytic bridge. -/
theorem euler_c1_liouville_m2 {a b : ℝ} (hb : 0 < b) (hab : b < a)
    {V : Vec3 → Vec3} {P : Vec3 → ℝ} (hsol : ProfileSolution a b V P) (hsub : Sublinear V)
    (bridge : PaperAnalyticBridge a b V P) :
    (∃ (v : Vec3) (C : ℝ), ∀ x : Vec3, V x = v ∧ P x = -a * ⟪v, x⟫_ℝ + C) ∧
    (Filter.Tendsto V radialAtTop (nhds 0) → ∀ x : Vec3, V x = 0) ∧
    ((∃ p : ℝ, 0 < p ∧ InLorentzWeak p V) → ∀ x : Vec3, V x = 0) :=
  euler_c1_liouville_m1 hb hab hsol hsub bridge (provedM2Hypotheses hb hab hsol hsub bridge)

/-- Both the leading spin-one profile and its remainder are bounded at infinity. -/
private theorem sublinear_of_spin_one_tail {V : Vec3 → Vec3} (htail : HasSpinOneTail V) :
    Sublinear V := by
  let e := EuclideanSpace.equiv (Fin 3) ℝ
  let C : Vec3 →L[ℝ] Vec3 :=
    (e.symm.toLinearMap.comp ((crossProduct (toFun3 e3)).comp e.toLinearMap)).toContinuousLinearMap
  have hrad : Tendsto (fun x : Vec3 => ‖x‖) radialAtTop atTop := tendsto_comap
  have hbdd : ∀ᶠ x in radialAtTop, ‖V x‖ ≤ 1 + ‖C‖ := by
    filter_upwards [htail.bound one_pos, hrad (eventually_ge_atTop 1)] with x hx hR
    have hpos : 0 < ‖x‖ := zero_lt_one.trans_le hR
    have hdec : ‖x‖ ^ (-(5 : ℝ) / 4) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hR (by norm_num)
    have hrem : ‖V x - SpinOneLeading x‖ ≤ ‖x‖ ^ (-(5 : ℝ) / 4) := by
      simpa [Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)] using hx
    have hlead : ‖SpinOneLeading x‖ ≤ ‖C‖ := by
      unfold SpinOneLeading
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)]
      calc
        _ ≤ ‖x‖ ^ (-(9 : ℝ) / 4) * (‖C‖ * ‖x‖) :=
          mul_le_mul_of_nonneg_left (C.le_opNorm x) (Real.rpow_nonneg hpos.le _)
        _ = ‖C‖ * (‖x‖ ^ (-(9 : ℝ) / 4) * ‖x‖) := by ring
        _ = ‖C‖ * ‖x‖ ^ (-(5 : ℝ) / 4) := by
          rw [← Real.rpow_add_one hpos.ne']
          norm_num
        _ ≤ ‖C‖ := mul_le_of_le_one_right (norm_nonneg _) hdec
    linarith [norm_le_insert' (V x) (SpinOneLeading x)]
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  filter_upwards [hbdd, hrad (eventually_ge_atTop ((1 + ‖C‖) / ε))] with x hx hR
  simpa [Real.norm_of_nonneg (norm_nonneg x), mul_comm ε] using hx.trans ((div_le_iff₀ hε).mp hR)

/-- The spin-one tail is incompatible with a profile satisfying the analytic bridge. -/
theorem spin1_tail_exclusion_m2 {V : Vec3 → Vec3} {P : Vec3 → ℝ}
    (hsol : ProfileSolution (5 / 9 : ℝ) (4 / 9 : ℝ) V P) (htail : HasSpinOneTail V)
    (bridge : PaperAnalyticBridge (5 / 9 : ℝ) (4 / 9 : ℝ) V P) : False :=
  spin1_tail_exclusion_m1 hsol htail bridge
    (provedM2Hypotheses (by norm_num) (by norm_num) hsol (sublinear_of_spin_one_tail htail) bridge)

end
