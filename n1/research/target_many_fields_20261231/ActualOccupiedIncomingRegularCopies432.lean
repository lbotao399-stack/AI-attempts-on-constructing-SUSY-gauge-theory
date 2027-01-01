import ActualLemma11SameLawComponentFactor432

/-! ORIGINAL OCCUPIED Integrand §3 regular exponential series input:
unlike pure-gauge optional Mayer labels, incoming E has repeated
literal numbered occurrences BEFORE first connected gas. Same
physical label may appear m times, with original one m! divisor.
B/K and ordinary optional variants remain once. These raw E copies
are distinct from the later omitted connected-log correction copies. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators
variable {E Seed K Optional : Type}[Fintype E][DecidableEq E]
  [DecidableEq Seed][DecidableEq K][DecidableEq Optional]
variable (N M:ℕ+)(L:ℕ)(cutN:Paper.Lattice N)
variable (mult:E→ℕ)

abbrev ActualIncomingRegularCopy:=Σ e:E,Fin (mult e)
abbrev ActualOccupiedOptionalKey:=Optional⊕ActualIncomingRegularCopy mult

omit [DecidableEq E] in
/-- Actual complete chosen multiplicity and ordinary optional keys.
Every incoming regular copy occurs exactly once in this fixed term. -/
def actualOccupiedSelectedBank (B:Finset Seed)(Kset:Finset K)(O:Finset Optional):
    ActualFiniteGasSelection (Seed:=Seed) (K:=K) (Optional:=ActualOccupiedOptionalKey (Optional:=Optional) mult) where
  mandatorySeed:=B
  incomingK:=Kset
  optional:=O.image Sum.inl ∪ Finset.univ.image Sum.inr

variable (Bset:Finset Seed)(Kset:Finset K)(O:Finset Optional)
abbrev OccupiedS:=actualOccupiedSelectedBank mult Bset Kset O
abbrev OccupiedKey:=ActualSelectedGasKey (OccupiedS mult Bset Kset O)
variable (D:OccupiedKey mult Bset Kset O→ActualOutputDecoratedRead N M)

def actualIncomingCopyKey (e:E)(i:Fin (mult e)):OccupiedKey mult Bset Kset O:=
  ⟨.inr (.inr (.inr ⟨e,i⟩)),by
    classical
    apply Finset.mem_union_right
    apply Finset.mem_union_right
    apply Finset.mem_image.mpr
    refine ⟨.inr ⟨e,i⟩,?_,rfl⟩
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨e,i⟩,Finset.mem_univ _,rfl⟩)⟩

/-- Literal repeated E copies have the same source-label anchor;
even if marked derivatives attach additional reads, no copy loses
that original anchor. Thus every copy belongs to ONE actual graph
component. -/
theorem actualIncomingCopiesOneComponent
    (anchor:E→NativeSite M.val)
    (hAnchor:∀e i,anchor e∈projectedDecoratedSupport N M L cutN
      (D (actualIncomingCopyKey mult Bset Kset O e i)))
    (e:E)(i j:Fin (mult e)):
    actualPhysicalComponentOf N M L cutN (OccupiedS mult Bset Kset O) D
      (actualIncomingCopyKey mult Bset Kset O e i)=
    actualPhysicalComponentOf N M L cutN (OccupiedS mult Bset Kset O) D
      (actualIncomingCopyKey mult Bset Kset O e j):=
  (actualPhysicalComponentOf_exact N M L cutN (OccupiedS mult Bset Kset O) D _ _).mpr
    (actualProjectedSharedRead_join N M L cutN D _ _ (anchor e) (hAnchor e i) (hAnchor e j))

abbrev OccupiedComp:=ActualPhysicalComponent N M L cutN (OccupiedS mult Bset Kset O) D
local instance : DecidableEq (OccupiedComp N M L cutN mult Bset Kset O D) := Classical.decEq _

def actualIncomingCountAt (e:E)(c:OccupiedComp N M L cutN mult Bset Kset O D):ℕ:=by
  classical
  exact (Finset.univ.filter (fun i:Fin (mult e)=>
    actualPhysicalComponentOf N M L cutN (OccupiedS mult Bset Kset O) D
      (actualIncomingCopyKey mult Bset Kset O e i)=c)).card

/-- At positive multiplicity, the entire count is in one actual
component; at every other graph member, count zero (0!=1). -/
theorem actualIncomingCountAllOrZero
    (anchor:E→NativeSite M.val)
    (hAnchor:∀e i,anchor e∈projectedDecoratedSupport N M L cutN
      (D (actualIncomingCopyKey mult Bset Kset O e i)))
    (e:E)(hm:0 < mult e)(c:OccupiedComp N M L cutN mult Bset Kset O D):
    actualIncomingCountAt N M L cutN mult Bset Kset O D e c=
      if actualPhysicalComponentOf N M L cutN (OccupiedS mult Bset Kset O) D
        (actualIncomingCopyKey mult Bset Kset O e ⟨0,hm⟩)=c then mult e else 0:=by
  classical
  let C0:=actualPhysicalComponentOf N M L cutN (OccupiedS mult Bset Kset O) D
    (actualIncomingCopyKey mult Bset Kset O e ⟨0,hm⟩)
  have he:∀i:Fin (mult e),actualPhysicalComponentOf N M L cutN (OccupiedS mult Bset Kset O) D
      (actualIncomingCopyKey mult Bset Kset O e i)=C0:=
    fun i=>actualIncomingCopiesOneComponent N M L cutN mult Bset Kset O D anchor hAnchor e i ⟨0,hm⟩
  unfold actualIncomingCountAt
  by_cases hc:C0=c
  · rw [if_pos hc]
    have hf:(Finset.univ.filter (fun i:Fin (mult e)=>
      actualPhysicalComponentOf N M L cutN (OccupiedS mult Bset Kset O) D
        (actualIncomingCopyKey mult Bset Kset O e i)=c))=Finset.univ:=by
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
      exact (he i).trans hc
    rw [hf,Finset.card_univ,Fintype.card_fin]
  · rw [if_neg hc]
    have hf:(Finset.univ.filter (fun i:Fin (mult e)=>
      actualPhysicalComponentOf N M L cutN (OccupiedS mult Bset Kset O) D
        (actualIncomingCopyKey mult Bset Kset O e i)=c))=∅:=by
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,iff_false]
      exact fun hh=>hc ((he i).symm.trans hh)
    rw [hf,Finset.card_empty]

/-- Exactly the original one incoming exponential factorial per
literal E label, derived from actual physical graph assignment.
This is not the distinct later Ursell n! or omitted correction m!. -/
theorem actualIncomingFactorialOnce
    (anchor:E→NativeSite M.val)
    (hAnchor:∀e i,anchor e∈projectedDecoratedSupport N M L cutN
      (D (actualIncomingCopyKey mult Bset Kset O e i)))
    (e:E):
    (∏c:OccupiedComp N M L cutN mult Bset Kset O D,
      (actualIncomingCountAt N M L cutN mult Bset Kset O D e c).factorial)=(mult e).factorial:=by
  classical
  by_cases hm:0 < mult e
  · let c0:=actualPhysicalComponentOf N M L cutN (OccupiedS mult Bset Kset O) D
      (actualIncomingCopyKey mult Bset Kset O e ⟨0,hm⟩)
    calc
      _=(actualIncomingCountAt N M L cutN mult Bset Kset O D e c0).factorial:=by
        apply Finset.prod_eq_single c0
        · intro c _ hne
          rw [actualIncomingCountAllOrZero N M L cutN mult Bset Kset O D anchor hAnchor e hm c,if_neg hne.symm]
          rfl
        · intro h; exact False.elim (h (Finset.mem_univ _))
      _=_:=by rw [actualIncomingCountAllOrZero N M L cutN mult Bset Kset O D anchor hAnchor e hm c0,if_pos rfl]
  · have hm0:mult e=0:=Nat.eq_zero_of_not_pos hm
    have hzero:∀c:OccupiedComp N M L cutN mult Bset Kset O D,
        actualIncomingCountAt N M L cutN mult Bset Kset O D e c=0:=by
      intro c
      unfold actualIncomingCountAt
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i _
      exact hm (Nat.zero_lt_of_lt i.isLt)
    simp [hzero,hm0]

omit [DecidableEq E] in
/-- Exact incoming numerator power before gas, on the literal
numbered copy roster. Original exponential factorial stays separate
from all occurrence/target exterior coefficients. -/
theorem actualIncomingCopyNumerator (a:E→ℂ):
    (∏i:ActualIncomingRegularCopy mult,a i.1)=∏e:E,(a e)^(mult e):=by
  rw [Fintype.prod_sigma]
  simp

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualIncomingFactorialOnce
#print axioms Step17Source.Occupied.HardTwo.actualIncomingCopyNumerator
