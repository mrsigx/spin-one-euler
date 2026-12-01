import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

open scoped InnerProductSpace Matrix

abbrev Vec1 := EuclideanSpace ℝ (Fin 1)
abbrev Vec2 := EuclideanSpace ℝ (Fin 2)
abbrev Vec3 := EuclideanSpace ℝ (Fin 3)
abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ
abbrev Mat3C := Matrix (Fin 3) (Fin 3) ℂ

noncomputable section

def stdBasis : OrthonormalBasis (Fin 3) ℝ Vec3 := EuclideanSpace.basisFun (Fin 3) ℝ
def basisVec (i : Fin 3) : Vec3 := stdBasis i
def e1 : Vec3 := basisVec 0
def e2 : Vec3 := basisVec 1
def e3 : Vec3 := basisVec 2

def toFun3 (v : Vec3) : Fin 3 → ℝ := (EuclideanSpace.equiv (Fin 3) ℝ) v
def ofFun3 (v : Fin 3 → ℝ) : Vec3 := (EuclideanSpace.equiv (Fin 3) ℝ).symm v

def complexifyMat3 (A : Mat3) : Mat3C := A.map (algebraMap ℝ ℂ)
def cof3 (D : Mat3) : Mat3 := (Matrix.adjugate D)ᵀ
def symPart (A : Mat3) : Mat3 := (1 / 2 : ℝ) • (A + Aᵀ)

theorem isHermitian_symPart (A : Mat3) : (symPart A).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  ext i j
  simp [symPart, Matrix.transpose_apply]
  ring

def axialVec (A : Mat3) : Vec3 := ofFun3 ![A 2 1 - A 1 2, A 0 2 - A 2 0, A 1 0 - A 0 1]
def cross3 (u v : Vec3) : Vec3 := ofFun3 (crossProduct (toFun3 u) (toFun3 v))

def fderivToMat3 (L : Vec3 →L[ℝ] Vec3) : Mat3 :=
  LinearMap.toMatrix stdBasis.toBasis stdBasis.toBasis L.toLinearMap

def jac (F : Vec3 → Vec3) (x : Vec3) : Mat3 := fderivToMat3 (fderiv ℝ F x)
def div3 (F : Vec3 → Vec3) (x : Vec3) : ℝ := Matrix.trace (jac F x)
def curl3 (F : Vec3 → Vec3) (x : Vec3) : Vec3 := axialVec (jac F x)
def grad3 (P : Vec3 → ℝ) (x : Vec3) : Vec3 :=
  (InnerProductSpace.toDual ℝ Vec3).symm (fderiv ℝ P x)

def radialAtTop : Filter Vec3 := Filter.comap (fun x : Vec3 => ‖x‖) Filter.atTop

def Sublinear (V : Vec3 → Vec3) : Prop :=
  Asymptotics.IsLittleO radialAtTop V (fun x : Vec3 => ‖x‖)

def InLorentzWeak (p : ℝ) (V : Vec3 → Vec3) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t →
    MeasureTheory.volume {x : Vec3 | t < ‖V x‖} ≤ ENNReal.ofReal (C / t ^ p)

def drift (b : ℝ) (V : Vec3 → Vec3) (x : Vec3) : Vec3 := b • x + V x
def modifiedPressure (a b : ℝ) (P : Vec3 → ℝ) (x : Vec3) : ℝ := P x - (a * b / 2) * ‖x‖ ^ 2
def driftHead (a b : ℝ) (V : Vec3 → Vec3) (P : Vec3 → ℝ) (x : Vec3) : ℝ :=
  (1 / 2) * ‖drift b V x‖ ^ 2 + modifiedPressure a b P x
def unmodifiedHead (V : Vec3 → Vec3) (P : Vec3 → ℝ) (x : Vec3) : ℝ :=
  (1 / 2) * ‖V x‖ ^ 2 + P x

def momRes (a b : ℝ) (V : Vec3 → Vec3) (P : Vec3 → ℝ) (x : Vec3) : Vec3 :=
  a • V x + (fderiv ℝ V x) (drift b V x) + grad3 P x

def ProfileSolution (a b : ℝ) (V : Vec3 → Vec3) (P : Vec3 → ℝ) : Prop :=
  ContDiff ℝ 1 V ∧ ContDiff ℝ 1 P ∧ (∀ x, div3 V x = 0) ∧ (∀ x, momRes a b V P x = 0)

def LiuNormalizedSolution (γ : ℝ) (U : Vec3 → Vec3) (Q : Vec3 → ℝ) : Prop :=
  ContDiff ℝ 1 U ∧ ContDiff ℝ 1 Q ∧ (∀ x, div3 U x = 0) ∧
  (∀ x, (1 - γ) • U x + (fderiv ℝ U x) (γ • x + U x) + grad3 Q x = 0)

def IsBadEquilibrium (b : ℝ) (V : Vec3 → Vec3) (p : Vec3) : Prop :=
  drift b V p = 0 ∧
  ∃ v : Vec3, v ≠ 0 ∧ (3 * b) * ‖v‖ ^ 2 < ⟪v, ofFun3 (symPart (jac (drift b V) p) *ᵥ toFun3 v)⟫_ℝ

def SpinOneLeading (x : Vec3) : Vec3 := (‖x‖ ^ (-(9 : ℝ) / 4)) • cross3 e3 x

def HasSpinOneTail (V : Vec3 → Vec3) : Prop :=
  Asymptotics.IsLittleO radialAtTop
    (fun x : Vec3 => V x - SpinOneLeading x)
    (fun x : Vec3 => ‖x‖ ^ (-(5 : ℝ) / 4))

def D0_lin (a b : ℝ) : Mat3 :=
  !![0, 1, 0; 0, -(a - b), 0; 0, 0, a + 2 * b]

def H0_lin (a b : ℝ) : Mat3 :=
  D0_lin a b - b • (1 : Mat3)

def V_lin (a b : ℝ) (x : Vec3) : Vec3 :=
  ofFun3 (H0_lin a b *ᵥ toFun3 x)

def P_lin (a b : ℝ) (x : Vec3) : ℝ :=
  -(1 / 2 : ℝ) * dotProduct (toFun3 x) (((H0_lin a b ^ 2 + (a + b) • H0_lin a b)) *ᵥ toFun3 x)

def z_lin (a b : ℝ) (x : Vec3) (t : ℝ) : Vec3 :=
  ofFun3 ![
    x 0 - (1 / (a - b)) * (Real.exp ((a - b) * t) - 1) * x 1,
    Real.exp ((a - b) * t) * x 1,
    Real.exp (-(a + 2 * b) * t) * x 2
  ]

end
