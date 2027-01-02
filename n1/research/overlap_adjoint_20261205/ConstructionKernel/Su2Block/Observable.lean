import Su2Block.Borel
import Su2Construction.WordLift

/-! Full exterior coefficients with bounded Borel dependence on the links. The coefficient space may be different from the lattice on which the links live. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

variable {I J : Type}

inductive Observable (n : ℕ) (I : Type) : (Config n → Bra I) → Prop where
  | const (p : Bra I) : Observable n I (fun _ => p)
  | add {P Q : Config n → Bra I} : Observable n I P → Observable n I Q →
      Observable n I (fun U => P U + Q U)
  | mulScalar {P : Config n → Bra I} {f : Config n → ℂ} : Bounded n f → Observable n I P →
      Observable n I (fun U => f U • P U)

variable {P Q : Config n → Bra I}

theorem Observable.sum (S : Finset J) (F : J → Config n → Bra I)
    (h : ∀ i ∈ S, Observable n I (F i)) :
    Observable n I (fun U => ∑ i ∈ S, F i U) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .const _
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h _ (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem Observable.product (hp : Observable n I P) (hq : Observable n I Q) :
    Observable n I (fun U => P U * Q U) := by
  induction hp with
  | const p =>
    induction hq with
    | const q => exact .const _
    | add _ _ h g => simp only [mul_add]; exact h.add g
    | mulScalar hf _ h => simp only [Algebra.mul_smul_comm]; exact .mulScalar hf h
  | add _ _ h g => simp only [add_mul]; exact h.add g
  | mulScalar hf _ h => simp only [smul_mul_assoc]; exact .mulScalar hf h

theorem Observable.precomp (hp : Observable n I P) {f : Config l → Config n} (hf : Measurable f) :
    Observable l I (fun V => P (f V)) := by
  induction hp with
  | const p => exact .const _
  | add _ _ h g => exact h.add g
  | mulScalar a _ h =>
    obtain ⟨ha,M,hM,hb⟩ := a
    exact .mulScalar ⟨ha.comp hf,M,hM,fun U => hb _⟩ h

theorem Observable.linear (hp : Observable n I P) (A : Config n → Bra I →ₗ[ℂ] Bra J)
    (h : ∀ p, Observable n J (fun U => A U p)) :
    Observable n J (fun U => A U (P U)) := by
  induction hp with
  | const p => exact h p
  | add _ _ a b => simp only [map_add]; exact a.add b
  | mulScalar hf _ a => simp only [map_smul]; exact .mulScalar hf a

theorem Observable.read (hp : Observable n I P) (F : Config n → Ket I)
    (h : ∀ p, Bounded n (fun U => F U p)) :
    Bounded n (fun U => F U (P U)) := by
  induction hp with
  | const p => exact h p
  | add _ _ a b => simp only [map_add]; exact a.add b
  | mulScalar hf _ a => simp only [map_smul,smul_eq_mul]; exact hf.mul a

end XuGap.Su2Construction.Block
end
