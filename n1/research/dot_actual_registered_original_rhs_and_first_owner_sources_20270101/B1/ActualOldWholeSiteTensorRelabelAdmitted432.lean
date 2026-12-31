import ActualOldWholeSiteTensorDecorationResolution432

/-! Original tensor leg numbering may be changed ONLY by
simultaneously transporting the entire actual tensor record,
including undirected partner, owner and complete assignment
reads. No arbitrary new geometric/path selection. -/
namespace Step17Source.Occupied.Marked
noncomputable section
variable {n m:ℕ}{Leg Leg' Owner OPath PPath Read:Type}
variable [Fintype Leg][DecidableEq Leg][Fintype Leg'][DecidableEq Leg']
variable (R:ActualOldWholeSiteTensorRecord432 n m Leg Owner OPath PPath Read)
variable (e:Leg≃Leg')

def actualOldTensorDecorationRelabel432
    (e:Leg≃Leg'):ActualOldWholeSiteLegDecoration432 n m Leg OPath PPath→
      ActualOldWholeSiteLegDecoration432 n m Leg' OPath PPath
  | .opened out p=>.opened out p
  | .paired j p=>.paired (e j) p

def actualOldWholeSiteTensorRelabel432:
    ActualOldWholeSiteTensorRecord432 n m Leg' Owner OPath PPath Read where
  slot i:=R.slot (e.symm i)
  owner i:=R.owner (e.symm i)
  deco i:=actualOldTensorDecorationRelabel432 e (R.deco (e.symm i))
  ownReads i:=R.ownReads (e.symm i)
  guardReads:=R.guardReads
  actualEligible:=R.actualEligible

theorem actualOldWholeSiteTensorRelabel_deco432(i:Leg):
    (actualOldWholeSiteTensorRelabel432 R e).deco (e i)=
      actualOldTensorDecorationRelabel432 e (R.deco i):=by
  simp [actualOldWholeSiteTensorRelabel432]

theorem actualOldWholeSiteTensorRelabel_pair432(i j:Leg)(p:PPath):
    (actualOldWholeSiteTensorRelabel432 R e).deco (e i)=.paired (e j) p↔
      R.deco i=.paired j p:=by
  rw [actualOldWholeSiteTensorRelabel_deco432]
  cases h:R.deco i with
  | opened out q=>simp [actualOldTensorDecorationRelabel432,h]
  | paired k q=>simp [actualOldTensorDecorationRelabel432,h,e.injective.eq_iff]

theorem actualOldWholeSiteTensorRelabel_admitted432:
    (actualOldWholeSiteTensorRelabel432 R e).admitted↔R.admitted:=by
  constructor
  · rintro ⟨hp,hE⟩
    constructor
    · intro i j p hij
      have h:=hp (e i) (e j) p
        ((actualOldWholeSiteTensorRelabel_pair432 R e i j p).mpr hij)
      exact ⟨fun he=>h.1 (congrArg e he),
        (actualOldWholeSiteTensorRelabel_pair432 R e j i p).mp h.2⟩
    · intro i
      simpa [actualOldWholeSiteTensorRelabel432] using hE (e i)
  · rintro ⟨hp,hE⟩
    constructor
    · intro i j p hij
      have he:=hp (e.symm i) (e.symm j) p
        ((actualOldWholeSiteTensorRelabel_pair432 R e (e.symm i) (e.symm j) p).mp
          (by simpa using hij))
      exact ⟨fun h=>he.1 (congrArg e.symm h),
        by simpa using (actualOldWholeSiteTensorRelabel_pair432 R e (e.symm j) (e.symm i) p).mpr he.2⟩
    · intro i
      exact hE (e.symm i)

/-- Actual owner and all ordered individual read lists
transport literally; complete guard list does not acquire
a new query or disappear on a numerical zero. -/
theorem actualOldWholeSiteTensorRelabel_reads432(i:Leg):
    (actualOldWholeSiteTensorRelabel432 R e).ownReads (e i)=R.ownReads i∧
    (actualOldWholeSiteTensorRelabel432 R e).owner (e i)=R.owner i∧
    (actualOldWholeSiteTensorRelabel432 R e).slot (e i)=R.slot i:=by
  simp [actualOldWholeSiteTensorRelabel432]

section OwnerRead
variable [DecidableEq Owner][DecidableEq Read]

/-- Site/role support is the union of all genuine tensor
leg reads plus the owner's original full guard list.
Order is retained in each leg and guards; union only used
for physical dependency closure, not numerical product. -/
def actualOldWholeSiteTensorOwnerReadSet432
    {L:Type}[Fintype L]
    (Q:ActualOldWholeSiteTensorRecord432 n m L Owner OPath PPath Read)(k:Owner):Finset Read:=
  (Q.guardReads k).toFinset∪
    ((Finset.univ:Finset L).filter fun i=>Q.owner i=k).biUnion
      (fun i=>(Q.ownReads i).toFinset)

theorem actualOldWholeSiteTensorRelabel_ownerRead432(k:Owner):
    actualOldWholeSiteTensorOwnerReadSet432 (actualOldWholeSiteTensorRelabel432 R e) k=
      actualOldWholeSiteTensorOwnerReadSet432 R k:=by
  classical
  ext v
  simp only [actualOldWholeSiteTensorOwnerReadSet432,Finset.mem_union,Finset.mem_toFinset,
    Finset.mem_biUnion,Finset.mem_filter,Finset.mem_univ,true_and,actualOldWholeSiteTensorRelabel432]
  congr 1
  constructor
  · rintro ⟨i,hi,hv⟩
    exact ⟨e.symm i,hi,hv⟩
  · rintro ⟨i,hi,hv⟩
    exact ⟨e i,by simpa using hi,by simpa using hv⟩

/-- Numerical profile product is a separate product over
the true designated per-leg profile ARGUMENT lists,
including repetitions (these are not all numerical reads).
A leg reindex leaves this exact product unchanged, not
merely dependency set. The original owner-level profile
argument list is one additional fixed product. -/
def actualOldWholeSiteTensorOwnerProfile432
    {L:Type}[Fintype L]
    (Q:ActualOldWholeSiteTensorRecord432 n m L Owner OPath PPath Read)(k:Owner)
    (args:L→List Read)(guardArgs:Owner→List Read)(f:Read→ℂ):ℂ:=
  ((guardArgs k).map f).prod*
    ∏i:L,if Q.owner i=k then ((args i).map f).prod else 1

theorem actualOldWholeSiteTensorRelabel_ownerProfile432(k:Owner)
    (args:Leg→List Read)(guardArgs:Owner→List Read)(f:Read→ℂ):
    actualOldWholeSiteTensorOwnerProfile432 (actualOldWholeSiteTensorRelabel432 R e) k
      (fun i=>args (e.symm i)) guardArgs f=
      actualOldWholeSiteTensorOwnerProfile432 R k args guardArgs f:=by
  classical
  unfold actualOldWholeSiteTensorOwnerProfile432
  congr 1
  apply Fintype.prod_equiv e.symm
  intro i
  rfl
end OwnerRead

end
end Step17Source.Occupied.Marked
