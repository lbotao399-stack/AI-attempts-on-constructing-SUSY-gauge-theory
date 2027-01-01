import NativeBound.Endpoints

/-! Produce the full filtered renormalization from local prices before any phase or late-period assumption. -/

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

open LatticeGap (Factor wordWeight)
open LatticeDag.Symmetry (coeffL)
variable {tr : Trajectory} {s N r q t d i : ℕ} {w : Width}
variable {A : Design tr}
variable {B : Label →ₗ[ℂ] Raw} {D : Renormalization tr}

def Estimated (A : Design tr) : Prop := ∀ d, InputsAt A d

def Uses (D : Renormalization tr) (A : Design tr) (B : Label →ₗ[ℂ] Raw) :=
  fam D = WeightTurn.combine (WeightTurn.switched A.live A.rows B)

theorem Estimated.priced (a : Estimated A) : WeightTurn.Priced tr A.live A.rows := by
  intro d v p
  constructor
  · intro i N u γ
    rw [A.on u]
    exact (A.run d i N u).weighted.filtration ((a d).degree i N u) _ _
  · intro γ l ε e
    obtain ⟨C,_,c⟩ := (a d).power p γ l e
    exact ⟨C,c⟩

theorem Estimated.build (a : Estimated A) (h : WeightTurn.Lift B) :
    ∃! D : Renormalization tr, Uses D A B :=
  WeightTurn.build a.priced h

theorem Estimated.supplies (a : Estimated A) :
    ∃ B, WeightTurn.Lift B ∧ ∃! D : Renormalization tr, Uses D A B := by
  obtain ⟨B,b⟩ := WeightTurn.exists_lift
  exact ⟨B,b,a.build b⟩

theorem Uses.active (h : Uses D A B) {v : Label} (p : WeightTurn.PureWeight d v)
    (u : A.live d i N) :
    D.ren i N v = (A.run d i N u).weighted.native v :=
  (WeightTurn.realized h d v p i N u).trans (A.on u v)

theorem Uses.inactive (h : Uses D A B) {v : Label} (p : WeightTurn.PureWeight d v)
    (u : ¬ A.live d i N) :
    D.ren i N v = WeightTurn.insertion B v := by
  classical
  exact (WeightTurn.built_at h p i N).trans (if_neg u)

end NativeBound

#print axioms NativeBound.Estimated.priced
#print axioms NativeBound.Estimated.build
#print axioms NativeBound.Estimated.supplies
#print axioms NativeBound.Uses.active
#print axioms NativeBound.Uses.inactive
