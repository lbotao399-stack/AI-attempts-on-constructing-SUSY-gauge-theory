import ActualOccupiedIncomingRegularCopies432

/-! Literal old incoming exponential copy count receiver. Changing
only selected ordinary ratio subsets changes neither numbered
incoming copies nor their image in a corresponding true physical
component, provided that correspondence is supplied from the
complete projected support quotient. No first-post divisor module
is reconstructed here. Source only. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators
variable {E Seed K Optional:Type*}[Fintype E][DecidableEq E]
  [DecidableEq Seed][DecidableEq K][DecidableEq Optional]
variable (mult:E→ℕ)(N M:ℕ+)(L:ℕ)(cutN:Paper.Lattice N)
variable (B:Finset Seed)(Ks:Finset K)(O O':Finset Optional)
local notation "S" => actualOccupiedSelectedBank mult B Ks O
local notation "S'" => actualOccupiedSelectedBank mult B Ks O'
variable (D:ActualSelectedGasKey S→ActualOutputDecoratedRead N M)
variable (D':ActualSelectedGasKey S'→ActualOutputDecoratedRead N M)
variable (c:ActualPhysicalComponent N M L cutN S D)
variable (c':ActualPhysicalComponent N M L cutN S' D')

theorem actualOldRatioIncomingCopyCount_eq432
    (hCopy:∀e:E,∀i:Fin(mult e),
      (actualPhysicalComponentOf N M L cutN S D
        (actualIncomingCopyKey mult B Ks O e i)=c) ↔
      (actualPhysicalComponentOf N M L cutN S' D'
        (actualIncomingCopyKey mult B Ks O' e i)=c'))
    (e:E):
    actualIncomingCountAt N M L cutN mult B Ks O D e c =
      actualIncomingCountAt N M L cutN mult B Ks O' D' e c':=by
  classical
  unfold actualIncomingCountAt
  congr 1
  ext i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  exact hCopy e i

theorem actualOldRatioIncomingCopyFactorialProduct_eq432
    (hCopy:∀e:E,∀i:Fin(mult e),
      (actualPhysicalComponentOf N M L cutN S D
        (actualIncomingCopyKey mult B Ks O e i)=c) ↔
      (actualPhysicalComponentOf N M L cutN S' D'
        (actualIncomingCopyKey mult B Ks O' e i)=c')):
    (∏e:E,((actualIncomingCountAt N M L cutN mult B Ks O D e c).factorial:ℂ)⁻¹)=
      ∏e:E,((actualIncomingCountAt N M L cutN mult B Ks O' D' e c').factorial:ℂ)⁻¹:=by
  apply Finset.prod_congr rfl
  intro e _
  rw [actualOldRatioIncomingCopyCount_eq432 mult N M L cutN B Ks O O' D D' c c' hCopy e]

end Step17Source.Occupied.HardTwo
