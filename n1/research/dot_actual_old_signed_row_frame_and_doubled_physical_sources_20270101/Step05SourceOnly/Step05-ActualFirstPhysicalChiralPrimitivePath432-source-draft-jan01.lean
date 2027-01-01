import ActualFirstHeldAuthorPrimitiveBindings432
import ActualOldThreeListPhysicalChiralPathCoeff432

/-! Literal author first W chirality per physical occurrence.
The true Pplus/Pminus are constant spin blocks with one Unit
path even at a zero entry; these are not a signed dense-kernel
cancellation and the structural zero path remains in the read
graph. The physical site reindex changes no spin or color index. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Paper.ActualAuthorGeneratedExteriorRead432
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
  OriginalActualThreeListOpenPairPaths851
open Matrix
variable {N M:ℕ+}{Read:Type}

def actualFirstAuthorChiralSide432 (i:Slot N):Bool:=
  decide (((Paper.ActualAuthorGeneratedExteriorRead432.slotEquiv N).symm i).2.1.val<2)

theorem actualFirstSpinSlotSplitChiral432(i:Slot N):
    decide ((actualSpinSlotSplit N i).1.2.val<2)=actualFirstAuthorChiralSide432 i:=rfl

theorem actualFirstFineCenteredSlotChiral432 (L:ℕ)(cut:Paper.Lattice N)(i:Slot N):
    decide ((actualFineCenteredSlot L cut i).1.2.val<2)=actualFirstAuthorChiralSide432 i:=rfl

theorem actualFirstColorPlusWrongRow432 (i j:SpinSite N)
    (h:decide(i.2.val<2)=false)(p:(actualColorPlusBlock (N:=N)(Read:=Read)).Path i j):
    (actualColorPlusBlock (N:=N)(Read:=Read)).coeff i j p=0:=by
  rcases i with ⟨x,a⟩
  rcases j with ⟨y,b⟩
  have hs:((1/2:ℂ) • ((1:Matrix (Fin 4)(Fin 4) ℂ)+Paper.gammaFive)) a b=0:=by
    fin_cases a <;> fin_cases b <;>
      simp [Paper.gammaFive,Matrix.one_apply] at h ⊢
  unfold actualColorPlusBlock actualColorSpinBlock
  simp [hs]

theorem actualFirstColorMinusWrongRow432 (i j:SpinSite N)
    (h:decide(i.2.val<2)=true)(p:(actualColorMinusBlock (N:=N)(Read:=Read)).Path i j):
    (actualColorMinusBlock (N:=N)(Read:=Read)).coeff i j p=0:=by
  rcases i with ⟨x,a⟩
  rcases j with ⟨y,b⟩
  have hs:((1/2:ℂ) • ((1:Matrix (Fin 4)(Fin 4) ℂ)-Paper.gammaFive)) a b=0:=by
    fin_cases a <;> fin_cases b <;>
      simp [Paper.gammaFive,Matrix.one_apply] at h ⊢
  unfold actualColorMinusBlock actualColorSpinBlock
  simp [hs]

/-- Actual noncentered author finite resolver, per genuine kept
path and physical spin/color row. -/
theorem actualFirstAuthorResolvedPlusWrong432
    (keep:∀i j,Finset ((actualColorPlusBlock (N:=N)(Read:=Read)).Path i j))
    (i j:Slot N)(h:actualFirstAuthorChiralSide432 i=false)
    (p:(actualAuthorResolvedFinite (actualColorPlusBlock (N:=N)(Read:=Read)) keep).Path i j):
    (actualAuthorResolvedFinite (actualColorPlusBlock (N:=N)(Read:=Read)) keep).coef i j p=0:=by
  unfold actualAuthorResolvedFinite actualResolvedColorCoefficient
  rw [actualFirstColorPlusWrongRow432 _ _ ((actualFirstSpinSlotSplitChiral432 i).trans h) _]
  rfl

theorem actualFirstAuthorResolvedMinusWrong432
    (keep:∀i j,Finset ((actualColorMinusBlock (N:=N)(Read:=Read)).Path i j))
    (i j:Slot N)(h:actualFirstAuthorChiralSide432 i=true)
    (p:(actualAuthorResolvedFinite (actualColorMinusBlock (N:=N)(Read:=Read)) keep).Path i j):
    (actualAuthorResolvedFinite (actualColorMinusBlock (N:=N)(Read:=Read)) keep).coef i j p=0:=by
  unfold actualAuthorResolvedFinite actualResolvedColorCoefficient
  rw [actualFirstColorMinusWrongRow432 _ _ ((actualFirstSpinSlotSplitChiral432 i).trans h) _]
  rfl

/-- Actual centered first physical resolver, with BOTH slots
using the original centered coordinate map. No spin phase or
independent color refit. -/
theorem actualFirstCenteredResolvedPlusWrong432 (L:ℕ)(cut:Paper.Lattice N)
    (keep:∀i j,Finset ((actualColorPlusBlock (N:=N)(Read:=Read)).Path i j))
    (i j:Slot N)(h:actualFirstAuthorChiralSide432 i=false)
    (p:(actualResolvedPhysicalFinite (actualColorPlusBlock (N:=N)(Read:=Read))
      (actualFineCenteredSlot L cut) (actualFineCenteredSlot L cut) keep).Path i j):
    (actualResolvedPhysicalFinite (actualColorPlusBlock (N:=N)(Read:=Read))
      (actualFineCenteredSlot L cut) (actualFineCenteredSlot L cut) keep).coef i j p=0:=by
  unfold actualResolvedPhysicalFinite
  rw [actualFirstColorPlusWrongRow432 _ _ ((actualFirstFineCenteredSlotChiral432 L cut i).trans h) _]
  rfl

theorem actualFirstCenteredResolvedMinusWrong432 (L:ℕ)(cut:Paper.Lattice N)
    (keep:∀i j,Finset ((actualColorMinusBlock (N:=N)(Read:=Read)).Path i j))
    (i j:Slot N)(h:actualFirstAuthorChiralSide432 i=true)
    (p:(actualResolvedPhysicalFinite (actualColorMinusBlock (N:=N)(Read:=Read))
      (actualFineCenteredSlot L cut) (actualFineCenteredSlot L cut) keep).Path i j):
    (actualResolvedPhysicalFinite (actualColorMinusBlock (N:=N)(Read:=Read))
      (actualFineCenteredSlot L cut) (actualFineCenteredSlot L cut) keep).coef i j p=0:=by
  unfold actualResolvedPhysicalFinite
  rw [actualFirstColorMinusWrongRow432 _ _ ((actualFirstFineCenteredSlotChiral432 L cut i).trans h) _]
  rfl

/-- Literal fixed held constant Pplus family used by the first
and corrected first actual primitive constructor. Its path
identity is the same Unit occurrence at every held argument. -/
def actualFirstHeldChiralPlus432 {Z:Type}(z0:Z)
    (L:ℕ)(cut:Paper.Lattice N)
    (keep:∀i j,Finset ((actualColorPlusBlock (N:=N)(Read:=Read)).Path i j)):
    ActualHeldPathFamily Z (Slot N)(Slot N):=
  actualPhysicalHeldFamily (fun _:Z=>actualColorPlusBlock (N:=N)(Read:=Read)) z0
    ⟨fun _ _ _=>Equiv.refl _,fun _ _ _ _=>rfl,fun _ _ _ _=>rfl,fun _ _ _ _=>rfl⟩
    (actualFineCenteredSlot L cut) (actualFineCenteredSlot L cut) keep

def actualFirstHeldChiralMinus432 {Z:Type}(z0:Z)
    (L:ℕ)(cut:Paper.Lattice N)
    (keep:∀i j,Finset ((actualColorMinusBlock (N:=N)(Read:=Read)).Path i j)):
    ActualHeldPathFamily Z (Slot N)(Slot N):=
  actualPhysicalHeldFamily (fun _:Z=>actualColorMinusBlock (N:=N)(Read:=Read)) z0
    ⟨fun _ _ _=>Equiv.refl _,fun _ _ _ _=>rfl,fun _ _ _ _=>rfl,fun _ _ _ _=>rfl⟩
    (actualFineCenteredSlot L cut) (actualFineCenteredSlot L cut) keep

theorem actualFirstHeldChiralPlusWrong432 {Z:Type}(z0 z:Z)
    (L:ℕ)(cut:Paper.Lattice N)
    (keep:∀i j,Finset ((actualColorPlusBlock (N:=N)(Read:=Read)).Path i j))
    (i j:Slot N)(h:actualFirstAuthorChiralSide432 i=false)
    (p:((actualFirstHeldChiralPlus432 z0 L cut keep).at z).Path i j):
    ((actualFirstHeldChiralPlus432 z0 L cut keep).at z).coef i j p=0:=by
  exact actualFirstCenteredResolvedPlusWrong432 L cut keep i j h p

theorem actualFirstHeldChiralMinusWrong432 {Z:Type}(z0 z:Z)
    (L:ℕ)(cut:Paper.Lattice N)
    (keep:∀i j,Finset ((actualColorMinusBlock (N:=N)(Read:=Read)).Path i j))
    (i j:Slot N)(h:actualFirstAuthorChiralSide432 i=true)
    (p:((actualFirstHeldChiralMinus432 z0 L cut keep).at z).Path i j):
    ((actualFirstHeldChiralMinus432 z0 L cut keep).at z).coef i j p=0:=by
  exact actualFirstCenteredResolvedMinusWrong432 L cut keep i j h p

/-- Instantiate the exact original open/ordered/continued
coefficient mismatch theorems on the literal physical first
constant chiral primitive banks. All other actual numerical
path banks are unchanged, including P*, P0, P1 corrections. -/
variable (L:ℕ)(cut:Paper.Lattice N)
variable (kp:∀i j,Finset ((actualColorPlusBlock (N:=N)(Read:=Read)).Path i j))
variable (km:∀i j,Finset ((actualColorMinusBlock (N:=N)(Read:=Read)).Path i j))
local notation "A"=>actualResolvedPhysicalFinite (actualColorPlusBlock (N:=N)(Read:=Read))
  (actualFineCenteredSlot L cut) (actualFineCenteredSlot L cut) kp
local notation "B"=>actualResolvedPhysicalFinite (actualColorMinusBlock (N:=N)(Read:=Read))
  (actualFineCenteredSlot L cut) (actualFineCenteredSlot L cut) km
local notation "χ"=>actualFirstAuthorChiralSide432 (N:=N)

theorem actualFirstCenteredOpenWrongCharge432
    (J C P:PathMatrix (Slot N)(Slot N))(Ep:PathMatrix(Slot M)(Slot N))
    (Eh:PathMatrix(Slot N)(Slot M))
    (i:ActualSlots (Slot N))(o:SignedSlot(Slot M))
    (h:actualOldOutputSide432 o≠actualOldPhysicalInputSide432 χ i)
    (p:(actualOpenPath A J C B P Ep Eh).Path i o):
    (actualOpenPath A J C B P Ep Eh).coef i o p=0:=
  actualOldOpenWrongCoeff432 χ A J C B P Ep Eh
    (actualFirstCenteredResolvedPlusWrong432 L cut kp)
    (actualFirstCenteredResolvedMinusWrong432 L cut km) i o h p

theorem actualFirstCenteredContinuedWrongCharge432
    (J C P M0 Mc:PathMatrix (Slot N)(Slot N))
    (i j:ActualSlots (Slot N))
    (h:actualOldPhysicalInputSide432 χ i=actualOldPhysicalInputSide432 χ j)
    (p:(actualContinuedPairPath A J C B P M0 Mc).Path i j):
    (actualContinuedPairPath A J C B P M0 Mc).coef i j p=0:=
  actualOldContinuedWrongCoeff432 χ A J C B P M0 Mc
    (actualFirstCenteredResolvedPlusWrong432 L cut kp)
    (actualFirstCenteredResolvedMinusWrong432 L cut km) i j h p

end Step17Source.Occupied.Marked
