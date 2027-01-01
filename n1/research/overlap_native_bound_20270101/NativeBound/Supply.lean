import NativeBound.Rotation

/-! The same global map realizes the prescribed sums on active labels. Specialization to the existing ordered fields needs equality with the chosen map. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter LevelFlow
open LatticeGap (Trajectory Renormalization)
open LatticeDag.OneMap OrderedIndex
open NativeFlow
namespace NativeBound

open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open LatticeGap (Factor wordWeight)
open LatticeDag.Symmetry (coeffL)
variable {tr : Trajectory} {s N r q t d i : ℕ} {w : Width}
variable {A : Design tr}
variable {B : Label →ₗ[ℂ] Raw} {D : Renormalization tr}
variable {x : ℝ} {h : ℕ → ℝ} {J : ℕ → ℕ}

theorem Uses.at_start (a : Uses D A B) {v : Label} (p : WeightTurn.PureWeight d v)
    (u : A.live d i N) (f : GoT.Test) (U : Config (tr.size i N)) :
    D.smear i N v f U =
      initialFactor tr (A.q d) (A.q d + 2 * A.K d) d • (A.run d i N u).sumAt i v f U :=
  ((A.run d i N u).weighted.smear i D v (a.active p u) f U).trans
    ((A.run d i N u).factor_sum i v f U)

theorem Schedule.supply (a : Schedule A x h J) (t : Reads A) :
    ∃ B, WeightTurn.Lift B ∧ ∃! D : Renormalization tr, Uses D A B ∧
      NativeFlow.Fixed D A.w A.r A.q A.K ∧ ∀ G, NullTwist.exteriorTest D G := by
  obtain ⟨V,l,D,e,u⟩ := a.estimated.supplies
  have f := e.fixed (a.turns t)
  exact ⟨V,l,D,⟨e,f,f.exterior⟩,fun _ z => u _ z.1⟩

open LatticeDag

theorem Uses.charge {P : LatticeGap.Programme} {o : Ordered.Fields P}
    {W : Design P.tr} {T : BoundsSplit.Notes P.tr} (e : Uses o.R0 W B)
    (a : Schedule W x h J) (t : Reads W) :
    ChargeTwo P T.G (zeroWords o) :=
  NativeFlow.Fixed.charge (B := T) (o := o) (e.fixed (a.turns t))

end NativeBound

#print axioms NativeBound.Uses.at_start
#print axioms NativeBound.Schedule.supply
#print axioms NativeBound.Uses.charge
