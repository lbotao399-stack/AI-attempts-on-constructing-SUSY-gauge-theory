import Step05ActualSelectedMIDConductance432
import Mathlib.Tactic

/-! Literal original changed-link component partition and selected
numeric conductance. Each actual stored MID link is owned by exactly
one actual region, independent of whether its numerical Δ is zero.
No repeated mark or per-region physical copy. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Paper
open scoped BigOperators
variable {N:ℕ+}{k:ℕ}

def actualSelectedRegionConductance432
    (X:Paper.GaugeField N)(UfineStar:Paper.GaugeField (N*2))
    (C:Finset (ActualMidStoredLink432 N))
    (order:(actualMidChangedRegionGraph432 C).ConnectedComponent≃Fin k)(j:Fin k):ℝ:=
  ∑e∈C,if actualMidRegionOf432 C order e=some j
    then actualSelectedMIDConductance432 X UfineStar e else 0

theorem actualSelectedRegionConductanceNonneg432
    (X:Paper.GaugeField N)(UfineStar:Paper.GaugeField (N*2))
    (C:Finset (ActualMidStoredLink432 N))
    (order:(actualMidChangedRegionGraph432 C).ConnectedComponent≃Fin k)(j:Fin k):
    0≤actualSelectedRegionConductance432 X UfineStar C order j:=by
  unfold actualSelectedRegionConductance432
  exact Finset.sum_nonneg fun e _=>by split <;> simp [actualSelectedMIDConductance432,actualAdjointConductance432]

theorem actualSelectedRegionConductancePartition432
    (X:Paper.GaugeField N)(UfineStar:Paper.GaugeField (N*2))
    (C:Finset (ActualMidStoredLink432 N))
    (order:(actualMidChangedRegionGraph432 C).ConnectedComponent≃Fin k):
    ∑j:Fin k,actualSelectedRegionConductance432 X UfineStar C order j=
      ∑e∈C,actualSelectedMIDConductance432 X UfineStar e:=by
  classical
  unfold actualSelectedRegionConductance432
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  let j:=order ((actualMidChangedRegionGraph432 C).connectedComponentMk ⟨e,he⟩)
  have hr:actualMidRegionOf432 C order e=some j:=by simp [actualMidRegionOf432,he,j]
  rw [hr]
  simp [Finset.sum_ite_eq,Finset.sum_ite_irrel]

theorem actualSelectedRegionConductanceTotalLe432
    (X:Paper.GaugeField N)(UfineStar:Paper.GaugeField (N*2))
    (C:Finset (ActualMidStoredLink432 N))
    (order:(actualMidChangedRegionGraph432 C).ConnectedComponent≃Fin k):
    ∑j:Fin k,actualSelectedRegionConductance432 X UfineStar C order j≤2*(C.card:ℝ):=by
  rw [actualSelectedRegionConductancePartition432]
  exact (Finset.sum_le_sum (fun e _=>actualAdjointConductanceLeTwo432
    (X e) (Paper.fermionLinks UfineStar e))).trans_eq (by simp;ring)

theorem actualSelectedRegionConductanceEqualsActualHybrid432
    (X:Paper.GaugeField N)(UfineStar:Paper.GaugeField (N*2))
    (C:Finset (ActualMidStoredLink432 N))
    (order:(actualMidChangedRegionGraph432 C).ConnectedComponent≃Fin k)(j:Fin k):
    ∑e∈C,actualAdjointConductance432
      (actualHybridMidField432 X (Paper.fermionLinks UfineStar) (actualMidRegionOf432 C order) (j.val+1) e)
      (actualHybridMidField432 X (Paper.fermionLinks UfineStar) (actualMidRegionOf432 C order) j.val e)=
    actualSelectedRegionConductance432 X UfineStar C order j:=by
  unfold actualSelectedRegionConductance432
  apply Finset.sum_congr rfl
  intro e _
  exact actualSelectedMIDHybridConductance432 X UfineStar (actualMidRegionOf432 C order) j e

theorem actualSelectedRegionConductanceZeroFromRawPass432
    (X:Paper.GaugeField N)(U UfineStar:Paper.GaugeField (N*2))
    (C:Finset (ActualMidStoredLink432 N))
    (order:(actualMidChangedRegionGraph432 C).ConnectedComponent≃Fin k)(j:Fin k)
    (hClip:∀e∈C,actualMidRegionOf432 C order e=some j→X e=Paper.fermionLinks U e)
    (h1:∀e∈C,actualMidRegionOf432 C order e=some j→
      U (Paper.fineSite e.1,e.2)=UfineStar (Paper.fineSite e.1,e.2))
    (h2:∀e∈C,actualMidRegionOf432 C order e=some j→
      U (Paper.fineSite e.1+Paper.unitStep e.2,e.2)=
        UfineStar (Paper.fineSite e.1+Paper.unitStep e.2,e.2)):
    actualSelectedRegionConductance432 X UfineStar C order j=0:=by
  unfold actualSelectedRegionConductance432
  apply Finset.sum_eq_zero
  intro e he
  by_cases hr:actualMidRegionOf432 C order e=some j
  · rw [if_pos hr]
    exact actualSelectedMIDConductanceZero432 X U UfineStar e (hClip e he hr) (h1 e he hr) (h2 e he hr)
  · rw [if_neg hr]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualSelectedRegionConductancePartition432
#print axioms Step17Source.Occupied.Marked.actualSelectedRegionConductanceEqualsActualHybrid432
