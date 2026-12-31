import B7ActualOldGammaFullOwnerRoster432
import ActualOldSelectedComponentInheritedRoleProjection432

/-! Original actual Γ current optional physical scalar roster.
All actual graph O vertices retained. This source repartitions
only NUMERICAL scalar factors: current selected ratio keys in
one ratio product, every other selected optional scalar in
base, and structural optional inherited role gets unmarked
unit. The original first divisor and marked subset-chain
positions stay unchanged. Source only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.NativeSchwartz XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualOrdinaryProjectedComponentWindow851
open scoped BigOperators
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {Seed:Type}[Fintype Seed]
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)
local notation "Owner"=>originalFullSeedComponent851 sites r
local instance : DecidableEq Owner:=Classical.decEq _
variable {E K Optional:Type}[Fintype E][DecidableEq E][DecidableEq K][DecidableEq Optional]
variable (mult:E→ℕ)(Kset:Finset K)(O:Finset Optional)
local notation "Bset"=>actualOldGlobalFullOwnerRoster432 sites r
local notation "Bank"=>actualOccupiedSelectedBank mult Bset Kset O
local notation "Key"=>ActualSelectedGasKey Bank

/-- Exact original optional key .inr .inr .inl, not an incoming
regular numbered exponent or a required B/K ticket. -/
def actualOldCurrentOptionalGasKey432(q:O):Key:=by
  classical
  exact ⟨.inr (.inr (.inl q.val)),Finset.mem_union_right _
    (Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨.inl q.val,Finset.mem_union_left _ (Finset.mem_image.mpr ⟨q.val,q.property,rfl⟩),rfl⟩))⟩

theorem actualOldCurrentOptionalGasKey_inj432:
    Function.Injective (actualOldCurrentOptionalGasKey432 sites r mult Kset O):=by
  intro q q' h
  apply Subtype.ext
  exact Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (congrArg Subtype.val h)))

variable (L:ℕ)(cutN:Paper.Lattice N)
variable (read0:Key→ActualOrdinaryDecoratedRead N.val M.val)
local notation "Read"=>actualOldGlobalOwnerDecoratedGraphRead432 sites r mult Kset O cutN read0
local notation "Comp"=>ActualPhysicalComponent N M L cutN Bank Read
variable (c:Comp)

/-- All current optional factors of this exact physical Γ.
No numerical nonzero-based support pruning. -/
def actualOldGammaCurrentOptional432:Finset Optional:=
  O.filter fun q=>∃hq:q∈O,
    actualOldCurrentOptionalGasKey432 sites r mult Kset O ⟨q,hq⟩∈c.val

theorem actualOldGammaCurrentOptionalMem432(q:O):
    q.val∈actualOldGammaCurrentOptional432 sites r mult Kset O L cutN read0 c↔
      actualOldCurrentOptionalGasKey432 sites r mult Kset O q∈c.val:=by
  classical
  simp [actualOldGammaCurrentOptional432,q.property]

local notation "OptΓ"=>actualOldGammaCurrentOptional432 sites r mult Kset O L cutN read0 c
variable {γ:Type}[Fintype γ]
variable (ratioKey:γ↪Optional)(hR:∀j,ratioKey j∈OptΓ)

def actualOldGammaNonRatioOptional432:Finset Optional:=
  OptΓ \ Finset.univ.image ratioKey

/-- Exact selected optional scalar product factors into the
literal selected ordered ratio-key subset and its complement.
No omission/duplication, even when numerical factors coincide
or a protected factor is zero. Same actual numerical argument. -/
theorem actualOldGammaOptionalProduct432 {Z:Type}
    (v:Optional→Z→ℂ)(z:Z):
    (∏q∈OptΓ,v q z)=
      (∏j:γ,v (ratioKey j) z)*
      (∏q∈actualOldGammaNonRatioOptional432 sites r mult Kset O L cutN read0 c ratioKey,v q z):=by
  classical
  have hsub:Finset.univ.image ratioKey⊆OptΓ:=by
    intro q hq
    obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hq
    exact hR j
  have hP: (∏q∈Finset.univ.image ratioKey,v q z)=∏j:γ,v (ratioKey j) z:=by
    rw [Finset.prod_image]
    exact fun _ _ _ _ he=>ratioKey.injective he
  rw [←hP]
  exact (Finset.prod_sdiff hsub).symm.trans (mul_comm _ _)

/-- Base contains exactly the selected nonratio optional scalar
product, with separately registered actual rare/other nonoptional
factor (not B, ratio, prior E/K or post-Wick determinant). The
incoming structural optional role must be identity when this
complete product is placed in Weight. -/
def actualOldGammaNonRatioBase432{Z:Type}
    (v:Optional→Z→ℂ)(extra:Z→ℂ)(z:Z):ℂ:=
  (∏q∈actualOldGammaNonRatioOptional432 sites r mult Kset O L cutN read0 c ratioKey,v q z)*extra z

end Step17Source.Occupied.Marked
