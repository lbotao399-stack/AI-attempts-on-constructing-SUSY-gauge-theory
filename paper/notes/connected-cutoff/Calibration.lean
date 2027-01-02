import SeaSource
import SeaScalar
import TopScalar

/-! # Exact orientation of the all-source kernel

The top row has the same value on every canonical occupied ket, even
if that ket is orthogonal to the reference sea. Evaluate it on the
reference itself to fix the Berezin orientation. -/
namespace Paper.Occupied
open YM.CF YM.CF.Fock Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace
noncomputable section
attribute [local instance] opCStarAlgebra
variable {n : Type*} [LinearOrder n] [Fintype n] {J P Q : Op n}

theorem reverse_pairing (hs : Jᵀ = -J) (ho : Jᵀ * J = 1)
    (hp : Pᵀ * J = J * P) : P * J = J * Pᵀ := by
  have e := congrArg (fun A => J * A * J) hp
  change J * (Pᵀ * J) * J = J * (J * P) * J at e
  rw [mul_assoc J (Pᵀ * J),mul_assoc Pᵀ,← mul_assoc J J,
    square_neg hs ho,mul_neg,mul_one,mul_neg,neg_mul,one_mul,neg_mul,neg_inj] at e
  exact e.symm

theorem top_on_filled (hs : Jᵀ = -J) (hu : J ∈ unitary (Op n))
    (hP : IsStarProjection P) (hp : P * J = J * Pᵀ) :
    acts (rawSource J hs Paper.top) (filled P J) =
      acts (rawSource J hs Paper.top) (vacuum n) := by
  refine (top_unique hs hu (acts (rawSource J hs Paper.top)).toLinearMap ?_
    (filled P J)).trans ?_
  · intro v ψ
    change acts (rawSource J hs Paper.top) (acts (raw J v) ψ) = 0
    rw [← act_mul,← raw_vector hs,← map_mul,top_kill]
    have he : body (ExteriorAlgebra.ι ℂ v : Grass n) = 0 := by
      rw [vector_gen,map_sum]
      simp [body_gen]
    change acts (rawSource J hs (body (ExteriorAlgebra.ι ℂ v) • Paper.top)) ψ = 0
    rw [he,zero_smul,map_zero,act_zero]
  · rw [filled,sea_scalar hP hp hu hs,one_smul]
    rfl

theorem oriented_sea (hs : Jᵀ = -J) (ho : Jᵀ * J = 1) (hu : J ∈ unitary (Op n))
    (hP : IsStarProjection P) (hp : Pᵀ * J = J * P)
    (hQ : IsStarProjection Q) (hq : Qᵀ * J = J * Q) (x : Grass n) :
    inner ℂ (filled Q J) (acts (rawSource J hs x) (filled P J)) *
      berezinOn (gaussianOn (J * (Q - (1-Q)))) =
        berezinOn (gaussianOn (J * (P - (1-Q))) * x) := by
  have p := reverse_pairing hs ho hp
  have q := reverse_pairing hs ho hq
  have e := filled_sea hP p hu hs
  have d := filled_sea hQ q hu hs
  have a := sea_gaussian hs ho hQ hq hQ hq d.1 d.1 1
  rw [map_one,act_one,inner_self_eq_norm_sq_to_K,d.2,mul_one,
    top_on_filled hs hu hQ q] at a
  norm_num at a
  rw [sea_gaussian hs ho hP hp hQ hq d.1 e.1 x,top_on_filled hs hu hP p,
    mul_right_comm,← a,one_mul]

end
end Paper.Occupied
