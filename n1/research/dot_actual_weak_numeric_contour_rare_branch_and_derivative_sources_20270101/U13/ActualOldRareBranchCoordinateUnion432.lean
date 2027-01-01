import ActualOldRareBranchPhysicalEvents432

/-! Actual branch-tail event union on one physical Used
Gaussian. A distinct physical link owns disjoint actual
color slots (at most three); all its active colors are
already present by true representative read completeness.
One positive energy inequality on the actual coordinate
union, not independent Gaussian events. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators
noncomputable section
variable {N:ℕ+}{I RR O E:Type}[Fintype I][DecidableEq I][Fintype RR]
  [Fintype O][Fintype E]
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable (A:ActualOrdinaryHeldPhysicalCoordinates N I RR)
local notation "Used"=>A.used
variable (R:ActualOldRareSelectedRead432 A (O:=O))
variable (S:ActualOldRareSelectedRead432 A (O:=E))
local notation "F"=>actualOldRareBranchEventUnion432 A R S

def actualOldRareBranchCoordinates432:Finset Used:=
  Finset.univ.filter (fun i=>(A.w.loc i.val).1∈F)

theorem actualOldRareBranchCoordinatesMem432(i:Used):
    i∈actualOldRareBranchCoordinates432 A R S↔(A.w.loc i.val).1∈F:=by
  simp [actualOldRareBranchCoordinates432]

/-- Literal injective physical coordinate (stored link,color)
from the actual Used subtype; the finite set of distinct
events supplies at most three colors per link. No coordinate
appears twice in this image. -/
def actualOldRareBranchCoordinateEmbed432:
    (actualOldRareBranchCoordinates432 A R S:Type)↪(F:Type)×Fin 3 where
  toFun i:=(⟨(A.w.loc i.val.val).1,
    (actualOldRareBranchCoordinatesMem432 A R S i.val).mp i.property⟩,(A.w.loc i.val.val).2)
  inj' i j he:=by
    apply Subtype.ext
    apply Subtype.ext
    apply A.w.loc.injective
    exact Prod.ext (congrArg (fun q=>q.1.val) he) (congrArg Prod.snd he)

theorem actualOldRareBranchCoordinateCard432:
    (actualOldRareBranchCoordinates432 A R S).card≤3*F.card:=by
  have h:=Fintype.card_le_of_injective _ (actualOldRareBranchCoordinateEmbed432 A R S).injective
  simpa [Fintype.card_prod,mul_comm] using h

/-- Optional exact whole-color cardinal for the true physical
active-link chart (its subtype has all three colors). Even
without this extra receipt the preceding upper bound is
sufficient for joint Gaussian tail pricing. -/
variable (hAllColor:∀e:Link N.val,(∃i:I,(A.w.loc i).1=e)→
  ∀c:Fin 3,∃i:I,A.w.loc i=(e,c))

def actualOldRareBranchCoordinateEquiv432(threshold:ℝ)(ht:0<threshold)(z:Used→ℝ)
    (h:actualOldRareBranchEvent432 A R S threshold z):
    (actualOldRareBranchCoordinates432 A R S:Type)≃(F:Type)×Fin 3:=by
  apply Equiv.ofBijective (actualOldRareBranchCoordinateEmbed432 A R S)
  refine ⟨(actualOldRareBranchCoordinateEmbed432 A R S).injective,?_⟩
  intro q
  obtain ⟨i,hi⟩:=actualOldRareBranchLiveHasCoordinate432 A R S threshold ht z h q.1.val q.1.property
  obtain ⟨j,hj⟩:=hAllColor q.1.val ⟨i.val,hi⟩ q.2
  have hu:j∈Used:=actualOldRareBranchChosenComplete432 A R S q.1.val q.1.property j (congrArg Prod.fst hj)
  let ju:Used:=⟨j,hu⟩
  have hh:ju∈actualOldRareBranchCoordinates432 A R S:=
    (actualOldRareBranchCoordinatesMem432 A R S ju).mpr (by simpa [ju,hj] using q.1.property)
  refine ⟨⟨ju,hh⟩,?_⟩
  exact Prod.ext (Subtype.ext (congrArg Prod.fst hj)) (congrArg Prod.snd hj)

theorem actualOldRareBranchNoiseSquare432(z:Used→ℝ)(e:Link N.val):
    (actualOldOccupiedUsedNoiseRadius432 A z e)^2=
      ∑i:Used,if (A.w.loc i.val).1=e then (z i)^2 else 0:=by
  unfold actualOldOccupiedUsedNoiseRadius432
  apply Real.sq_sqrt
  exact Finset.sum_nonneg (fun i _=>by split <;> positivity)

/-- Exact energy partition over physical designated events:
each Used coordinate has a single physical link. Repeated
numerical occurrence labels have already been deduplicated
for price only, and no extra independent sample appears. -/
theorem actualOldRareBranchCoordinateEnergyEq432(z:Used→ℝ):
    (∑e∈F,(actualOldOccupiedUsedNoiseRadius432 A z e)^2)=
      ∑i∈actualOldRareBranchCoordinates432 A R S,(z i)^2:=by
  simp_rw [actualOldRareBranchNoiseSquare432]
  rw [Finset.sum_comm]
  unfold actualOldRareBranchCoordinates432
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  simp [eq_comm]

theorem actualOldRareBranchCoordinateEnergyLower432
    (threshold:ℝ)(ht:0≤threshold)(z:Used→ℝ)
    (h:actualOldRareBranchEvent432 A R S threshold z):
    (F.card:ℝ)*threshold^2≤
      ∑i∈actualOldRareBranchCoordinates432 A R S,(z i)^2:=by
  rw [←actualOldRareBranchCoordinateEnergyEq432]
  calc
    _=∑e∈F,threshold^2:=by simp
    _≤_:=Finset.sum_le_sum (fun e he=>pow_le_pow_left₀ ht (h e he) 2)

end Step17Source.Occupied.Marked
