import C1EulerLiouville.ExpBlocks
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

open scoped Matrix
namespace RealJordan3x3
noncomputable section

private abbrev pack1 := (EuclideanSpace.equiv (Fin 1) ℝ).symm
private abbrev pack2 := (EuclideanSpace.equiv (Fin 2) ℝ).symm

/-- Put the negative planar eigenline first and group the two remaining
coordinates in a Euclidean plane. -/
private def regroup : (Vec1 × (Fin 2 → ℝ)) ≃ₗ[ℝ] Vec1 × Vec2 where
  toFun x := (pack1 ![x.2 0], pack2 ![x.1 0, x.2 1])
  invFun y := (pack1 ![y.2 0], ![y.1 0, y.2 1])
  left_inv x := by apply Prod.ext <;> ext i <;> fin_cases i <;> rfl
  right_inv x := by apply Prod.ext <;> ext i <;> fin_cases i <;> rfl
  map_add' x y := by apply Prod.ext <;> ext i <;> fin_cases i <;> rfl
  map_smul' c x := by apply Prod.ext <;> ext i <;> fin_cases i <;> rfl

private def diagonalPlane (a b : ℝ) : Vec2 →L[ℝ] Vec2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => pack2 ![a * v 0, b * v 1]
      map_add' := by intro v w; ext i; fin_cases i <;> apply mul_add
      map_smul' := by
        intro t v
        ext i
        fin_cases i
        · change a * (t * v 0) = t * (a * v 0); ring
        · change b * (t * v 1) = t * (b * v 1); ring }

private theorem diagonal_contracts {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (v : Vec2) :
    ‖diagonalPlane a b v‖ ≤ ‖v‖ := by
  have h₀ : |a * v 0| ≤ |v 0| := by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) ha
  have h₁ : |b * v 1| ≤ |v 1| := by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hb
  have hsq : ‖diagonalPlane a b v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change (a * v 0)^2 + (b * v 1)^2 ≤ (v 0)^2 + (v 1)^2
    exact add_le_add (sq_le_sq.mpr h₀) (sq_le_sq.mpr h₁)
  nlinarith [norm_nonneg v]

private def projCoord {n : ℕ} (i : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).comp
    (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap

private theorem exp_neg_coordinate (L : Vec3 →L[ℝ] Vec3) (T : Vec3 →L[ℝ] ℝ)
    (r : ℝ) (h : ∀ v, T (L v) = r * T v) (v : Vec3) :
    T (NormedSpace.exp (-L) v) = Real.exp (-r) * T v := by
  rw [exp_apply_intertwine T (-L) ((-r) • ContinuousLinearMap.id ℝ ℝ) (fun w => ?_) v,
      exp_smul_id_apply, smul_eq_mul]
  simp [h]

/-- The real mixed-spectrum case, after choosing an eigenbasis of the plane.
The nonnegative planar eigenvalue is allowed to equal the axial eigenvalue. -/
def from_plane_eigenbasis (L : Vec3 →L[ℝ] Vec3) (M : Vec2 →L[ℝ] Vec2) (k : ℝ)
    (e : Vec3 ≃L[ℝ] Vec1 × Vec2) (hk : 0 < k)
    (he : ∀ v, e (L v) = (k • (e v).1, M (e v).2))
    (α β : ℝ) (hα : α < 0) (hβ : 0 ≤ β) (u : Module.Basis (Fin 2) ℝ Vec2)
    (hu : ∀ i, M (u i) = ((![α, β] : Fin 2 → ℝ) i) • u i) :
    AdaptedSplitting (NormedSpace.exp (-L)) := by
  let rates : Fin 2 → ℝ := ![α, β]
  have hcoord (i : Fin 2) (v : Vec2) :
      u.equivFun (M v) i = rates i * u.equivFun v i := by
    have hlin : (u.coord i).comp M.toLinearMap = rates i • u.coord i := by
      apply u.ext
      intro j
      change u.repr (M (u j)) i = rates i * u.repr (u j) i
      rw [hu, map_smul, Finsupp.smul_apply, smul_eq_mul, u.repr_self_apply]
      by_cases hij : j = i <;> simp [hij, rates]
    exact LinearMap.congr_fun hlin v
  let E := e.trans (((ContinuousLinearEquiv.refl ℝ Vec1).prodCongr
    u.equivFun.toContinuousLinearEquiv).trans regroup.toContinuousLinearEquiv)
  let p₀ := (projCoord (0 : Fin 1)).comp ((ContinuousLinearMap.fst ℝ Vec1 Vec2).comp E.toContinuousLinearMap)
  let p₁ := (projCoord (0 : Fin 2)).comp ((ContinuousLinearMap.snd ℝ Vec1 Vec2).comp E.toContinuousLinearMap)
  let p₂ := (projCoord (1 : Fin 2)).comp ((ContinuousLinearMap.snd ℝ Vec1 Vec2).comp E.toContinuousLinearMap)
  have h₀ (v) : p₀ (L v) = α * p₀ v := by
    change u.equivFun (e (L v)).2 0 = α * u.equivFun (e v).2 0
    rw [he]; exact hcoord 0 _
  have h₁ (v) : p₁ (L v) = k * p₁ v := by
    change (e (L v)).1 0 = k * (e v).1 0
    rw [he]; rfl
  have h₂ (v) : p₂ (L v) = β * p₂ v := by
    change u.equivFun (e (L v)).2 1 = β * u.equivFun (e v).2 1
    rw [he]; exact hcoord 1 _
  let μ := Real.exp (-α)
  have hμ : 1 < μ := Real.one_lt_exp_iff.mpr (neg_pos.mpr hα)
  refine .oneTwo ⟨E, μ • ContinuousLinearMap.id ℝ Vec1,
    diagonalPlane (Real.exp (-k)) (Real.exp (-β)), ?_,
    (1+μ)/2, μ, ⟨by linarith, by linarith⟩, ?_, ?_⟩
  · intro v
    apply Prod.ext
    · ext i; fin_cases i
      exact exp_neg_coordinate L p₀ α h₀ v
    · ext i; fin_cases i
      · exact exp_neg_coordinate L p₁ k h₁ v
      · exact exp_neg_coordinate L p₂ β h₂ v
  · intro v
    change μ * ‖v‖ ≤ ‖μ • v‖
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  · intro v
    apply (diagonal_contracts (a := Real.exp (-k)) (b := Real.exp (-β)) ?_ ?_ v).trans
    · exact le_mul_of_one_le_left (norm_nonneg _) (by linarith)
    · rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by linarith)
    · rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hβ)

end
end RealJordan3x3
