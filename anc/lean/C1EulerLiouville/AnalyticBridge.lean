import C1EulerLiouville.Defs

open scoped InnerProductSpace Matrix

structure CompleteC1Flow (B : Vec3 → Vec3) : Type where
  Φ : ℝ → Vec3 → Vec3
  h_zero : ∀ x : Vec3, Φ 0 x = x
  h_add : ∀ t s : ℝ, ∀ x : Vec3, Φ (t + s) x = Φ t (Φ s x)
  h_cont_joint : Continuous (Function.uncurry Φ)
  h_contDiff_space : ∀ t : ℝ, ContDiff ℝ 1 (Φ t)
  h_cont_fderiv_joint : Continuous (fun p : ℝ × Vec3 => fderiv ℝ (Φ p.1) p.2)
  h_ode : ∀ t : ℝ, ∀ x : Vec3, HasDerivAt (fun s => Φ s x) (B (Φ t x)) t
  h_var_ode : ∀ t : ℝ, ∀ x : Vec3,
    HasDerivAt (fun s => fderiv ℝ (Φ s) x) ((fderiv ℝ B (Φ t x)).comp (fderiv ℝ (Φ t) x)) t

noncomputable def backwardOrbit {B : Vec3 → Vec3} (flow : CompleteC1Flow B) (x : Vec3) (t : ℝ) : Vec3 :=
  flow.Φ (-t) x

def backwardOmegaLimitSet {B : Vec3 → Vec3} (flow : CompleteC1Flow B) (x : Vec3) : Set Vec3 :=
  ⋂ n : ℕ, closure (backwardOrbit flow x '' Set.Ici (n : ℝ))

structure C1CauchyWeber (a b : ℝ) (V : Vec3 → Vec3) (P : Vec3 → ℝ)
    (flow : CompleteC1Flow (drift b V)) : Prop where
  eq9 : ∀ (x : Vec3) (t : ℝ),
    curl3 V (flow.Φ t x) = Real.exp (-(a + 2 * b) * t) • (fderiv ℝ (flow.Φ t) x) (curl3 V x)

structure HarmonicGradientBound (V : Vec3 → Vec3) : Prop where
  opNorm_bound :
    ContDiff ℝ 1 V →
    (∀ y : Vec3, div3 V y = 0) →
    (∀ y : Vec3, curl3 V y = 0) →
    ∀ (x : Vec3) (R M : ℝ), 0 < R →
      (∀ y ∈ Metric.closedBall x R, ‖V y‖ ≤ M) →
      ‖fderiv ℝ V x‖ ≤ (3 / R) * M

structure AdaptedSplittingData (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (D : Vec3 →L[ℝ] Vec3) : Type where
  equiv : Vec3 ≃L[ℝ] E × F
  DE : E →L[ℝ] E
  DF : F →L[ℝ] F
  hconj : ∀ v : Vec3, equiv (D v) = (DE (equiv v).1, DF (equiv v).2)
  lam' : ℝ
  mu : ℝ
  hrate : 1 < lam' ∧ lam' < mu
  hE_expand : ∀ e : E, mu * ‖e‖ ≤ ‖DE e‖
  hF_bound : ∀ u : F, ‖DF u‖ ≤ lam' * ‖u‖

inductive AdaptedSplitting (D : Vec3 →L[ℝ] Vec3) : Type where
  | oneTwo (data : AdaptedSplittingData Vec1 Vec2 D)
  | twoOne (data : AdaptedSplittingData Vec2 Vec1 D)

structure PaperAnalyticBridge (a b : ℝ) (V : Vec3 → Vec3) (P : Vec3 → ℝ) : Type where
  flow : CompleteC1Flow (drift b V)
  cauchyWeber : C1CauchyWeber a b V P flow
  harmonicBound : HarmonicGradientBound V

structure Rank2SingletonHypothesis (b : ℝ) (V : Vec3 → Vec3)
    (flow : CompleteC1Flow (drift b V)) : Prop where
  singleton_of_bad :
    ∀ x p : Vec3, IsBadEquilibrium b V p → p ∈ backwardOmegaLimitSet flow x →
      backwardOmegaLimitSet flow x = {p}

structure M2PendingHypotheses (b : ℝ) (V : Vec3 → Vec3)
    (flow : CompleteC1Flow (drift b V)) : Type where
  rank2Singleton : Rank2SingletonHypothesis b V flow
  adaptedSplitting :
    ∀ p : Vec3, IsBadEquilibrium b V p → AdaptedSplitting (fderiv ℝ (flow.Φ (-1)) p)

def TrappedSet (f : Vec3 → Vec3) (U : Set Vec3) : Set Vec3 := ⋂ n : ℕ, (f^[n]) ⁻¹' U
def BadSet (b : ℝ) (V : Vec3 → Vec3) : Set Vec3 := {p : Vec3 | IsBadEquilibrium b V p}
def BadBasin {b : ℝ} (V : Vec3 → Vec3) (flow : CompleteC1Flow (drift b V)) : Set Vec3 :=
  {x : Vec3 | (backwardOmegaLimitSet flow x ∩ BadSet b V).Nonempty}
