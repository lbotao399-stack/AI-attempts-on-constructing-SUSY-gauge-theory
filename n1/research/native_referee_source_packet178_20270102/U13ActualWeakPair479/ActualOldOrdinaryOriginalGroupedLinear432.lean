import ActualOldOrdinaryOriginalStructuralShape432
import ActualOldOrdinaryCountablePositiveLinear432
/-! Literal grouped linear constructors at the same physical
path, common flat shape and canonical lift. No signed summation. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix BigOperators ENNReal
set_option maxHeartbeats 1000000
variable {I J Read:Type}

theorem actualOldOrdinaryOriginalGroupedAddMass432(N:ℕ)
    (A A' B B':ActualCountableColorPath I J Read)
    (hA:ActualOldOrdinaryOriginalShape432 A A')(hB:ActualOldOrdinaryOriginalShape432 B B')
    (site:I→Fin 4→ZMod N)(U:((Fin 4→ZMod N)×Fin 4)→SU2)
    (readF:((Fin 4→ZMod N)×Fin 4)→List Read)(a:ℝ)(i:I)(j:J)(c e:Fin 3):
    (actualOldOrdinaryOriginalGroupedEnd432 N (A.add B) (A'.add B') (hA.add hB).equiv site U readF a).positiveEntryMass i j c e =
      (actualOldOrdinaryOriginalGroupedEnd432 N A A' hA.equiv site U readF a).positiveEntryMass i j c e +
      (actualOldOrdinaryOriginalGroupedEnd432 N B B' hB.equiv site U readF a).positiveEntryMass i j c e:=by
  unfold ActualCountableColorPath.positiveEntryMass
  exact ENNReal.summable.tsum_sum ENNReal.summable

theorem actualOldOrdinaryOriginalGroupedScaleMass432(N:ℕ)
    (A A':ActualCountableColorPath I J Read)(h:ActualOldOrdinaryOriginalShape432 A A')(b:ℂ)
    (site:I→Fin 4→ZMod N)(U:((Fin 4→ZMod N)×Fin 4)→SU2)
    (readF:((Fin 4→ZMod N)×Fin 4)→List Read)(a:ℝ)(i:I)(j:J)(c e:Fin 3):
    (actualOldOrdinaryOriginalGroupedEnd432 N (A.scale b) (A'.scale b) (h.scale b b).equiv site U readF a).positiveEntryMass i j c e =
      ENNReal.ofReal ‖b‖*(actualOldOrdinaryOriginalGroupedEnd432 N A A' h.equiv site U readF a).positiveEntryMass i j c e:=by
  unfold ActualCountableColorPath.positiveEntryMass
  rw [←ENNReal.tsum_mul_left]
  apply tsum_congr
  intro p
  change A.Path i j at p
  unfold ActualCountableColorPath.pricedEntry actualOldOrdinaryOriginalGroupedEnd432
  dsimp only [ActualCountableColorPath.scale, ActualOldOrdinaryOriginalShape432.scale]
  rw [smul_mul_assoc,←smul_sub,Matrix.smul_apply,smul_eq_mul,norm_mul,mul_assoc,
    ENNReal.ofReal_mul (norm_nonneg b)] <;> rfl

theorem actualOldOrdinaryOriginalGroupedOneZero432(N:ℕ)[DecidableEq I]
    (site:I→Fin 4→ZMod N)(U:((Fin 4→ZMod N)×Fin 4)→SU2)
    (readF:((Fin 4→ZMod N)×Fin 4)→List Read)(a:ℝ)(i j:I)(c e:Fin 3):
    let O:ActualCountableColorPath I I Read:=ActualCountableColorPath.one
    (actualOldOrdinaryOriginalGroupedEnd432 N O O (ActualOldOrdinaryOriginalShape432.refl O).equiv site U readF a).positiveEntryMass i j c e=0:=by
  have hz:(canonicalRoute (0:Fin 4→ℤ))=[]:=by
    apply List.length_eq_zero_iff.mp
    rw [canonicalRoute_length]
    simp
  simp only [ActualCountableColorPath.positiveEntryMass]
  trans ∑'p:Unit,(0:ℝ≥0∞)
  · apply tsum_congr
    intro p
    simp [ActualCountableColorPath.pricedEntry,actualOldOrdinaryOriginalGroupedEnd432,
    ActualCountableColorPath.one,ActualOldOrdinaryOriginalShape432.refl,actualOldOrdinaryOriginalPathTransport432,hz,adjoint_one]
  · simp
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalGroupedAddMass432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalGroupedScaleMass432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalGroupedOneZero432
