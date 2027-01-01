import ActualOldNativeHeldTreeOneUnified432
/-! Original actual non-tree links partition into held frozen and
regular active links, each with all three original color coordinates.
This is the exact counting factor in (11.3), not an arbitrary Nnt. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualGeneratedAffineMask851
 XuGap.ActualFiniteSU2OverlapU01 XuGap.Sprint19
open scoped BigOperators
noncomputable section
variable (N M:ℕ+)(L:ℕ)
local instance b1GaussianPhysicalCountsN : NeZero N.val:=⟨N.ne_zero⟩
local instance b1GaussianPhysicalCountsM : NeZero M.val:=⟨M.ne_zero⟩
local instance b1GaussianPhysicalCountsMetric : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {Seed:Type}[Fintype Seed](sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
def actualOldNativeActiveLinks432:Finset (Link N.val):=
  Finset.univ.filter fun e=>actualActiveLink sites L r tree e=true
def actualOldNativeFrozenLinks432:Finset (Link N.val):=
  Finset.univ.filter fun e=>actualFrozenLink sites L r tree e=true
def actualOldNativeNonTreeLinks432:Finset (Link N.val):=
  Finset.univ.filter fun e=>tree e=false
theorem actualOldNativeFrozenImpliesNonTree432(e:Link N.val)
    (hf:actualFrozenLink sites L r tree e=true):tree e=false:=by
  cases ht:tree e
  · rfl
  · have hn:=actualOldNativeTreeNotFrozenUnified432 sites L r tree e ht
    rw [hn] at hf
    contradiction
theorem actualOldNativePhysicalLinksPartition432:
    Disjoint (actualOldNativeActiveLinks432 N M L sites r tree) (actualOldNativeFrozenLinks432 N M L sites r tree)∧
      actualOldNativeActiveLinks432 N M L sites r tree∪actualOldNativeFrozenLinks432 N M L sites r tree=
        actualOldNativeNonTreeLinks432 N tree:=by
  classical
  constructor
  · apply Finset.disjoint_left.mpr
    intro e hA hF
    have ha:actualActiveLink sites L r tree e=true:=(Finset.mem_filter.mp hA).2
    have hf:actualFrozenLink sites L r tree e=true:=(Finset.mem_filter.mp hF).2
    simp [actualActiveLink,hf] at ha
  · ext e
    simp only [Finset.mem_union,actualOldNativeActiveLinks432,actualOldNativeFrozenLinks432,
      actualOldNativeNonTreeLinks432,Finset.mem_filter,Finset.mem_univ,true_and]
    by_cases ht:tree e=true
    · have hf:=actualOldNativeTreeNotFrozenUnified432 sites L r tree e ht
      simp [actualActiveLink,ht,hf]
    · have ht0:=Bool.eq_false_of_not_eq_true ht
      cases hf:actualFrozenLink sites L r tree e <;> simp [actualActiveLink,ht0,hf]
theorem actualOldNativePhysicalLinkCounts432:
    (actualOldNativeNonTreeLinks432 N tree).card=
      (actualOldNativeActiveLinks432 N M L sites r tree).card+
      (actualOldNativeFrozenLinks432 N M L sites r tree).card:=by
  obtain ⟨hd,he⟩:=actualOldNativePhysicalLinksPartition432 N M L sites r tree
  rw [←he,Finset.card_union_of_disjoint hd]
theorem actualOldNativePhysicalActiveColorCount432:
    Fintype.card (ActualOldOrdinaryActiveCol432 N M L sites r tree)=
      3*(actualOldNativeActiveLinks432 N M L sites r tree).card:=by
  classical
  have hEq:actualOldOrdinaryActiveCols432 N M L sites r tree=
      (actualOldNativeActiveLinks432 N M L sites r tree).product (Finset.univ:Finset (Fin 3)):=by
    ext q
    simp [actualOldOrdinaryActiveCols432,actualOldNativeActiveLinks432]
  rw [Fintype.card_coe,hEq]
  calc
    _=(actualOldNativeActiveLinks432 N M L sites r tree).card*(Finset.univ:Finset (Fin 3)).card:=
      Finset.card_product _ _
    _=_:=by rw [Finset.card_univ,Fintype.card_fin,Nat.mul_comm]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativePhysicalLinksPartition432
#print axioms Step17Source.Occupied.Marked.actualOldNativePhysicalLinkCounts432
#print axioms Step17Source.Occupied.Marked.actualOldNativePhysicalActiveColorCount432
