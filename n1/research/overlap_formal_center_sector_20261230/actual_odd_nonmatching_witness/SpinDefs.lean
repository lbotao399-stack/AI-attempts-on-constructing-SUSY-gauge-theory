import PhysicalSeed

/-! Signed axis tables and a decidable certificate for their orientation.
A positive quarter turn sends a to b and b to minus a. At each pivot,
turn its current image back to the pivot axis, then correct a negative
sign by turning the pivot and the last axis through a half turn. -/
set_option autoImplicit false
open YM YM.Lattice YM.CF YM.CF.Lat
namespace Actual1655.EvenFlux

def quarterAxis (a b : Axis) (u : Axis × Bool) : Axis × Bool :=
  if a = b then u else
  if u.1 = a then (b,u.2) else
  if u.1 = b then (a,!u.2) else u

def spinClear (f : Axis → Axis × Bool) (i : Axis) (j : Axis) : Axis × Bool :=
  let u := quarterAxis (f i).1 i (f j)
  if (f i).2 then quarterAxis i 3 (quarterAxis i 3 u) else u

def spinReduced (p : Equiv.Perm Axis) (s : Axis → Bool) : Axis → Axis × Bool :=
  spinClear (spinClear (spinClear (fun i => (p i, s i)) 0) 1) 2

abbrev SpinPositive (p : Equiv.Perm Axis) (s : Axis → Bool) : Prop :=
  ∀ i, spinReduced p s i = (i,false)

noncomputable def signedGamma (p : Equiv.Perm Axis) (s : Axis → Bool)
    (i : Axis) : Op SpinIdx :=
  if s i then -gammaOp (p i) else gammaOp (p i)

end Actual1655.EvenFlux
