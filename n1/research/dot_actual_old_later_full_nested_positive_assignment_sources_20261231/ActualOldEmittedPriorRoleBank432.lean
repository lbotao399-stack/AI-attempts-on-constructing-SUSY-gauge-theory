import ActualOldEmittedPhysicalExterior432

/-! Actual next chronological prior role bank from complete
emitted physical coefficient records. A later K is the genuine
already constructed final flagged coefficient, not a new product
of current startup collars. The emission map MUST be the original
additive coefficient-label grouping after connected log/packing
registration. Do not use it to factor a merged K into owners.
No numerical nonzero-based support pruning. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualExteriorCoefficientRead851
open OriginalActualThreeListArgumentMatrices948
open scoped BigOperators
noncomputable section
variable {N:ℕ+}{Q E K Optional Mark Read:Type}
  [DecidableEq E][DecidableEq K][Fintype Mark][LinearOrder Mark]
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable [LinearOrder (SignedSlot (Slot N.val))]
local notation "Basis" => Finset (SignedSlot (Slot N.val))
local notation "Ext" => OldInheritedExt432 N.val

/-- One original actual emission roster, in its own physical
order. Distinct Q positions remain distinct even if all their
numeric values or output bases coincide. Each Q value is an
additive term of one complete original emitted E/K coefficient,
not one factor of a product. All signed connected factors and
original factorials belong inside raw, before this record. -/
structure ActualOldEmittedPhysicalRoleSource432 where
  keys:List Q
  nodup:keys.Nodup
  emission:Q→E⊕K
  raw:Q→Finset Mark→Basis→ℂ
  price:Q→Finset Mark→Basis→ℝ
  priceBound:∀q∈keys,∀I A,‖raw q I A‖≤price q I A
  reads:Q→Finset Mark→List Read

variable (P:ActualOldEmittedPhysicalRoleSource432 (N:=N)
  (Q:=Q)(E:=E)(K:=K)(Mark:=Mark)(Read:=Read))

/-- Exact literal selected output label, regular or exceptional.
The original assigned source grouping is structural, not a
filter by nonzero of the actual numerical coefficient. -/
def actualOldEmittedRoleKeys432 (e:E⊕K):List Q:=
  P.keys.filter (fun q=>decide (P.emission q=e))

def actualOldEmittedRoleCoefficient432 (e:E⊕K)(I:Finset Mark)(A:Basis):ℂ:=
  ((actualOldEmittedRoleKeys432 P e).map (fun q=>P.raw q I A)).sum

def actualOldEmittedRolePrice432 (e:E⊕K)(I:Finset Mark)(A:Basis):ℝ:=
  ((actualOldEmittedRoleKeys432 P e).map (fun q=>P.price q I A)).sum

theorem actualOldEmittedRoleCoefficient_price432
    (e:E⊕K)(I:Finset Mark)(A:Basis):
    ‖actualOldEmittedRoleCoefficient432 P e I A‖≤actualOldEmittedRolePrice432 P e I A:=by
  unfold actualOldEmittedRoleCoefficient432 actualOldEmittedRolePrice432
  have h:∀q∈actualOldEmittedRoleKeys432 P e,‖P.raw q I A‖≤P.price q I A:=by
    intro q hq
    exact P.priceBound q (List.mem_of_mem_filter hq) I A
  generalize actualOldEmittedRoleKeys432 P e=keys at *
  induction keys with
  | nil=>simp
  | cons q qs ih=>
    simp only [List.map_cons,List.sum_cons]
    exact (norm_add_le _ _).trans (add_le_add (h q (by simp))
      (ih (fun u hu=>h u (by simp [hu]))))

/-- Full actual prior read list on every complete emitted
source record, including negative, owner and zero-term reads.
No new read arises merely from reconstructing exterior basis. -/
def actualOldEmittedRoleReads432 (e:E⊕K)(I:Finset Mark):List Read:=
  (actualOldEmittedRoleKeys432 P e).flatMap (fun q=>P.reads q I)

def actualOldEmittedRoleExterior432 (e:E⊕K)(I:Finset Mark):Ext:=
  actualOldEmittedExterior432 (actualOldEmittedRoleCoefficient432 P e) I

theorem actualOldEmittedRoleExterior_coeff432 (e:E⊕K)(I:Finset Mark)(A:Basis):
    actualOutputCoefficient A (actualOldEmittedRoleExterior432 P e I)=
      actualOldEmittedRoleCoefficient432 P e I A:=
  actualOldEmittedExterior_coeff432 _ _ _

/-- This is the actual NEXT original E/flagged-K input bank,
not a new physical law. A numbered E exponent copy reads the
same full original E log coefficient once under its own occurrence
number. Optional scalar remains its separately registered prior
scalar and is not implicitly a fresh marked source. -/
def actualOldEmittedNextPriorBank432 (mult:E→ℕ)(optional:Optional→ℂ):
    ActualOldChronologicalInheritedBank432 (N:=N)(E:=E)(S:=Optional)(K:=K)(Mark:=Mark)
      (mult:=mult) where
  oldE e I:=actualOldEmittedRoleExterior432 P (.inl e.1) I
  oldK k I:=actualOldEmittedRoleExterior432 P (.inr k) I
  optional:=optional

theorem actualOldEmittedNextPriorE_price432 (mult:E→ℕ)(optional:Optional→ℂ)
    (e:Σe:E,Fin (mult e))(I:Finset Mark)(A:Basis):
    ‖actualOutputCoefficient A ((actualOldEmittedNextPriorBank432 P mult optional).oldE e I)‖≤
      actualOldEmittedRolePrice432 P (.inl e.1) I A:=by
  change ‖actualOutputCoefficient A (actualOldEmittedRoleExterior432 P (.inl e.1) I)‖≤_
  rw [actualOldEmittedRoleExterior_coeff432]
  exact actualOldEmittedRoleCoefficient_price432 P (.inl e.1) I A

theorem actualOldEmittedNextPriorK_price432 (mult:E→ℕ)(optional:Optional→ℂ)
    (k:K)(I:Finset Mark)(A:Basis):
    ‖actualOutputCoefficient A ((actualOldEmittedNextPriorBank432 P mult optional).oldK k I)‖≤
      actualOldEmittedRolePrice432 P (.inr k) I A:=by
  change ‖actualOutputCoefficient A (actualOldEmittedRoleExterior432 P (.inr k) I)‖≤_
  rw [actualOldEmittedRoleExterior_coeff432]
  exact actualOldEmittedRoleCoefficient_price432 P (.inr k) I A

end
end Step17Source.Occupied.Marked
