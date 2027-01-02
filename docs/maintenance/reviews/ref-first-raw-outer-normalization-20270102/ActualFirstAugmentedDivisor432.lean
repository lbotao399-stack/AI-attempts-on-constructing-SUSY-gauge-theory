import ActualOccupiedIncomingRegularCopies432
import ActualWickAugmentedGasSelection432

/-! First original numbered exponential divisor after actual
route/reference/window support augmentation. No second divisor.
Source candidate; use the same original label root on every copy. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators
variable {E Seed K Optional:Type}[Fintype E][DecidableEq E]
  [DecidableEq Seed][DecidableEq K][DecidableEq Optional]
variable (N M:ℕ+)(L:ℕ)(cutN:Paper.Lattice N)
variable (mult:E→ℕ)(Bset:Finset Seed)(Kset:Finset K)(O:Finset Optional)(n:ℕ)
local notation "Bank" => actualOccupiedSelectedBank mult Bset Kset O
local notation "B1" => actualWickAugmentedBank Bank n
variable (D:ActualSelectedGasKey B1→ActualOutputDecoratedRead N M)
local notation "C" => ActualPhysicalComponent N M L cutN B1 D
local notation "cp" => actualPhysicalComponentOf N M L cutN B1 D
local instance : DecidableEq C := Classical.decEq _
def firstAugmentedCopy432(e:E)(i:Fin (mult e)):ActualSelectedGasKey B1:=
  actualWickAugmentedOldKey Bank n (actualIncomingCopyKey mult Bset Kset O e i)
local notation "key" => firstAugmentedCopy432 mult Bset Kset O n
def firstAugmentedCount432(e:E)(c:C):ℕ:=
  (Finset.univ.filter (fun i:Fin (mult e)=>cp (key e i)=c)).card

theorem firstAugmentedDivisor432
    (anchor:E→NativeSite M.val)
    (hAnchor:∀e i,anchor e∈projectedDecoratedSupport N M L cutN (D (key e i)))
    (e:E):
    (∏c:C,(firstAugmentedCount432 N M L cutN mult Bset Kset O n D e c).factorial)=
      (mult e).factorial:=by
  classical
  by_cases hm:0<mult e
  · let c0:=cp (key e ⟨0,hm⟩)
    have he:∀i:Fin (mult e),cp (key e i)=c0:=fun i=>
      (actualPhysicalComponentOf_exact N M L cutN B1 D _ _).mpr
        (actualProjectedSharedRead_join N M L cutN D _ _
          (anchor e) (hAnchor e i) (hAnchor e ⟨0,hm⟩))
    have hc:∀c:C,firstAugmentedCount432 N M L cutN mult Bset Kset O n D e c=
      if c0=c then mult e else 0:=by
      intro c
      unfold firstAugmentedCount432
      simp_rw [he]
      split <;> simp_all
    calc
      _=(firstAugmentedCount432 N M L cutN mult Bset Kset O n D e c0).factorial:=by
        apply Finset.prod_eq_single c0
        · intro c _ hn
          rw [hc,if_neg hn.symm]
          rfl
        · intro h
          exact False.elim (h (Finset.mem_univ _))
      _=_:=by rw [hc,if_pos rfl]
  · have hzero:∀c:C,firstAugmentedCount432 N M L cutN mult Bset Kset O n D e c=0:=by
      intro c
      unfold firstAugmentedCount432
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i _
      exact hm (Nat.zero_lt_of_lt i.isLt)
    simp [hzero,Nat.eq_zero_of_not_pos hm]
end Step17Source.Occupied.HardTwo
