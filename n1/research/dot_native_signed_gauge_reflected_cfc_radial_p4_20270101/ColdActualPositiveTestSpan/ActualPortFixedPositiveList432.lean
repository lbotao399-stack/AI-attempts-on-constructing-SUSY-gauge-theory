import ActualPortEmuDressedOriginalPositive432
/-! Literal complex linear combinations of a finite list of actual
original positive tests, preserving the exact same original local
algebra via InRegion.cash/add/zero. No closure of arbitrary raw
nonphysical operator products is assumed. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock Matrix Finset
open scoped Classical BigOperators Matrix Matrix.Norms.L2Operator
attribute [local instance] YM.CF.opCStarAlgebra
noncomputable section
set_option maxHeartbeats 600000
def actualPortFixedTestLinComb432 {N:Side}:
    List (ℂ×YM.CF.Fixed.Test N)→YM.CF.Fixed.Test N
  | []=>0
  | x::xs=>x.1 • x.2 + actualPortFixedTestLinComb432 xs

theorem actualPortFixedPositiveList432 {N:Side}(i:Axis)
    (l:List (ℂ×YM.CF.Fixed.Test N))(h:∀ x∈l,YM.CF.Fixed.PositiveTest i x.2):
    YM.CF.Fixed.PositiveTest i (actualPortFixedTestLinComb432 l):=by
  change YM.CF.Fixed.InRegion (YM.CF.Fixed.positiveRegion (N:=N) i) false _
  induction l with
  | nil=>exact YM.CF.Fixed.InRegion.zero _ _
  | cons x l ih=>
    have hx:YM.CF.Fixed.InRegion (YM.CF.Fixed.positiveRegion (N:=N) i) false x.2:=h x (List.mem_cons_self)
    exact (hx.cash x.1).add (ih (fun y hy=>h y (List.mem_cons_of_mem x hy)))
end
end Paper
#print axioms Paper.actualPortFixedPositiveList432
