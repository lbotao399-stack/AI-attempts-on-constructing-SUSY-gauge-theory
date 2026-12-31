import OriginalSelectedRareCompanionSupport851
import OriginalActualSelectedHigherScoreSource432

/-! Actual selected rare representative and protected density score
receiver, not a newly sampled rare Gaussian or per-occurrence tail.
Group repeated failed tests by actual physical representative; keep
their full scalar/read payload. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.NativeSchwartz XuGap.OriginalActualSelectedHigherScoreSource432
open XuGap.OriginalActualHeldBellScore432
open scoped BigOperators
variable {I Rep Col O : Type*}
 [Fintype I] [DecidableEq Rep] [DecidableEq O] [Fintype Col]

abbrev ActualRareRepresentative (selected:Finset O) (key:O→Rep) :=
  {r:Rep // r∈selected.image key}

def selectedRareCoordinate
    (selected:Finset O)(key:O→Rep)(full:Rep×Col↪I):
    ActualRareRepresentative selected key × Col ↪ I :=
  (Function.Embedding.prodMap ⟨Subtype.val,Subtype.val_injective⟩
    (Function.Embedding.refl _)).trans full


/-- Exact deduplicated rare event for the actual image of selected
physical representatives. Not for the number of selected labels. -/
def actualRareEvent (selected:Finset O) (key:O→Rep) (full:Rep×Col↪I)
    (R:ℝ)(z:I→ℝ):Prop :=
  ∀ k:ActualRareRepresentative selected key,
    R^2≤∑ c:Col,(z (selectedRareCoordinate selected key full (k,c)))^2

theorem actualRareCompanionProductZero
    (selected:Finset O) (key:O→Rep) (pre:O→Finset O)
    (profile:O→(I→ℝ)→ℂ) (full:Rep×Col↪I) (R:ℝ) (z:I→ℝ)
    (hplateau:∀o∈selected,(∑ c:Col,(z (full (key o,c)))^2)<R^2→profile o z=1)
    (hfail:¬actualRareEvent selected key full R z):
    (∏o∈selected,originalSelectedRareVariant851 (pre o) profile o z)=0:=by
  apply originalSelectedRareProductSupport851 selected key pre profile full R z hplateau
  intro h
  apply hfail
  intro k
  exact h k.val k.property

/-- Fixed-order actual protected Bell score gives precisely the P0
and S polynomial envelope of the selected integrated owner.
F consists of actual selected log-density jets on ONE curve. -/
theorem actualSelectedScoreSupplier (A:Set (I→ℝ)) (F:ℕ→(I→ℝ)→ℂ) (n:ℕ)
    (B:ℝ) (hB:1≤B) (hA:MeasurableSet A)
    (hF:∀i,0<i→i≤n→Measurable (F i))
    (h:∀z∈A,∀i,0<i→i≤n→‖F i z‖≤B*(1+XuGap.OriginalActualHeldScorePrice432.energy z)):
    let P0:=fun z=>‖protectedBell A F n z‖
    let S:=((bell n).length:ℝ)*B^n
    0≤S ∧ Measurable P0 ∧ (∀z,‖protectedBell A F n z‖≤P0 z) ∧
      ∀z,0≤P0 z ∧ P0 z≤S*(1+∑i,(z i)^2)^n :=
  actual_higher_score_supplier A F n B hB hA hF h

#print axioms selectedRareCoordinate
#print axioms actualRareCompanionProductZero
#print axioms actualSelectedScoreSupplier
end Step17Source.Occupied.Marked
