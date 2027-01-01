import ActualMeasuredSpinCoisometry432

namespace Paper
open Matrix Complex
open scoped BigOperators
noncomputable section
variable {Cell Site : Type*} [Fintype Cell] [DecidableEq Cell] [Fintype Site] [DecidableEq Site]

/-- A physical AP sign multiplies the actual colour transport, not the spin matrix. -/
def actualSignedTransport (ap : Site → Bool)
  (T : Site → Matrix (Fin 3) (Fin 3) ℂ) (x : Site) : Matrix (Fin 3) (Fin 3) ℂ :=
  if ap x then T x else -T x

theorem actualSignedTransport_unitary (ap : Site → Bool)
    (T : Site → Matrix (Fin 3) (Fin 3) ℂ)
    (hT : ∀ x, T x * (T x)ᴴ = 1) (x : Site) :
    actualSignedTransport ap T x * (actualSignedTransport ap T x)ᴴ = 1 := by
  cases h : ap x <;> simp [actualSignedTransport,h,hT]

theorem actualSignedTransport_real (ap : Site → Bool)
    (T : Site → Matrix (Fin 3) (Fin 3) ℂ)
    (hT : ∀ x a b, star (T x a b) = T x a b) (x : Site) (a b : Fin 3) :
    star (actualSignedTransport ap T x a b) = actualSignedTransport ap T x a b := by
  cases h : ap x <;> simp [actualSignedTransport,h,hT]

theorem actualAPSignedSpinCoisometry (owner : Site → Cell) (ap : Site → Bool)
    (T : Site → Matrix (Fin 3) (Fin 3) ℂ)
    (c : Matrix (Fin 4) (Fin 4) ℂ)
    (hT : ∀ x, T x * (T x)ᴴ = 1)
    (hreal : ∀ x a b, star (T x a b) = T x a b)
    (hcard : ∀ i : Cell, (Finset.univ.filter fun x => owner x=i).card=81) :
    ownedUnsignedRow owner (actualSignedTransport ap T) *
      physicalMeasuredSpinPair Site c *
      (ownedUnsignedRow owner (actualSignedTransport ap T))ᵀ =
        physicalMeasuredSpinPair Cell c := by
  exact actualMeasuredSpinCoisometry owner (actualSignedTransport ap T) c
    (actualSignedTransport_unitary ap T hT) (actualSignedTransport_real ap T hreal) hcard

end
end Paper

#print axioms Paper.actualSignedTransport_unitary
#print axioms Paper.actualSignedTransport_real
#print axioms Paper.actualAPSignedSpinCoisometry
