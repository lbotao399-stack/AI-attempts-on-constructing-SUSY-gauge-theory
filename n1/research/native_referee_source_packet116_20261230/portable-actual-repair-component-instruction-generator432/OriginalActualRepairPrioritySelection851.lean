import OriginalActualRepairPriorityLaw851
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

/-! Actual site-priority tie null and measurable first minimum on
the SAME independent uniform component cube. Fixed priority ordering
is used only on the genuine zero-probability ties. -/
namespace XuGap.ActualRepairPriorityLaw851
open Set MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

def tieLinear (m:ℕ)(i j:Fin (m+1)):Priorities m→ₗ[ℝ]ℝ:=
  LinearMap.proj (R:=ℝ) (φ:=fun _:Fin (m+1)=>ℝ) i-LinearMap.proj (R:=ℝ) (φ:=fun _:Fin (m+1)=>ℝ) j

theorem actualTwoPriorityTieNull (m:ℕ)(i j:Fin (m+1))(hij:i≠j):
    volume {σ:Priorities m | σ i=σ j}=0:=by
  have he:{σ:Priorities m | σ i=σ j}=((tieLinear m i j).ker:Set (Priorities m)):=by
    ext σ
    simp [tieLinear,sub_eq_zero]
  rw [he]
  apply Measure.addHaar_submodule
  intro ht
  let σ:Priorities m:=fun k=>if k=i then 1 else 0
  have hm:σ∈(tieLinear m i j).ker:=by rw [ht];trivial
  have hh:σ i=σ j:=by simpa [tieLinear,sub_eq_zero] using hm
  simp [σ,hij.symm] at hh

theorem actualAllPriorityTiesNull (m:ℕ):
    volume {σ:Priorities m | ∃i j:Fin (m+1),i≠j ∧ σ i=σ j}=0:=by
  have he:{σ:Priorities m | ∃i j:Fin (m+1),i≠j ∧ σ i=σ j}=
    ⋃ ij:{p:Fin (m+1)×Fin (m+1)//p.1≠p.2},{σ:Priorities m | σ ij.val.1=σ ij.val.2}:=by
    ext σ
    constructor
    · rintro ⟨i,j,hij,h⟩
      exact mem_iUnion.mpr ⟨⟨(i,j),hij⟩,h⟩
    · intro h
      obtain ⟨ij,hh⟩:=mem_iUnion.mp h
      exact ⟨ij.val.1,ij.val.2,ij.property,hh⟩
  rw [he]
  exact measure_iUnion_null (fun ij=>actualTwoPriorityTieNull m _ _ ij.property)

def minimizingSites (m:ℕ)(σ:Priorities m):Finset (Fin (m+1)):=
  Finset.univ.filter (fun i=>σ i=minPriority m σ)

theorem minimizingSitesNonempty (m:ℕ)(σ:Priorities m):(minimizingSites m σ).Nonempty:=by
  obtain ⟨i,_,hi⟩:=Finset.exists_mem_eq_inf' Finset.univ_nonempty σ
  exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi.symm⟩⟩

def chosenMin (m:ℕ)(σ:Priorities m):Fin (m+1):=
  (minimizingSites m σ).min' (minimizingSitesNonempty m σ)

theorem chosenMinRead (m:ℕ)(σ:Priorities m):σ (chosenMin m σ)=minPriority m σ:=by
  have h:chosenMin m σ∈minimizingSites m σ:=Finset.min'_mem (minimizingSites m σ) (minimizingSitesNonempty m σ)
  exact (Finset.mem_filter.mp h).2

theorem chosenMinSpec (m:ℕ)(σ:Priorities m)(i:Fin (m+1)):
    chosenMin m σ=i↔(∀j,σ i≤σ j) ∧ (∀j,i > j → σ i < σ j):=by
  constructor
  · intro h
    have hread:=chosenMinRead m σ
    rw [h] at hread
    refine ⟨fun j=>?_,fun j hj=>?_⟩
    · rw [hread]
      exact (minPriorityRead m σ (σ j)).mpr ⟨j,le_rfl⟩
    · have hn:σ j≠σ i:=by
        intro he
        have hm:j∈minimizingSites m σ:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,he.trans hread⟩
        have hl:=Finset.min'_le _ j hm
        change chosenMin m σ≤j at hl
        omega
      exact lt_of_le_of_ne (by rw [hread];exact (minPriorityRead m σ (σ j)).mpr ⟨j,le_rfl⟩) (Ne.symm hn)
  · rintro ⟨ha,hb⟩
    have hread:=chosenMinRead m σ
    have hmin:σ i=minPriority m σ:=by
      apply le_antisymm
      · exact Finset.le_inf' _ _ (fun j _=>ha j)
      · exact (minPriorityRead m σ (σ i)).mpr ⟨i,le_rfl⟩
    have hm:i∈minimizingSites m σ:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,hmin⟩
    have hle:chosenMin m σ ≤ i := Finset.min'_le _ i hm
    by_contra! hn
    have hlt:chosenMin m σ < i := lt_of_le_of_ne hle hn
    have hh:=hb (chosenMin m σ) hlt
    rw [hmin,hread] at hh
    exact (lt_irrefl _ hh)

theorem chosenMinMeasurable (m:ℕ):Measurable (chosenMin m):=by
  apply measurable_to_countable'
  intro i
  have h:{σ:Priorities m | chosenMin m σ=i}=
      (⋂ j:Fin (m+1),{σ:Priorities m | σ i≤σ j})∩
      (⋂ j:{j:Fin (m+1)//j < i},{σ:Priorities m | σ i<σ j.val}):=by
    ext σ
    rw [mem_setOf_eq,chosenMinSpec]
    simp
  change MeasurableSet {σ:Priorities m | chosenMin m σ=i}
  rw [h]
  apply MeasurableSet.inter
  · apply MeasurableSet.iInter
    intro j
    exact measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j)
  · apply MeasurableSet.iInter
    intro j
    exact measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j.val)

end
end XuGap.ActualRepairPriorityLaw851
#print axioms XuGap.ActualRepairPriorityLaw851.actualTwoPriorityTieNull
#print axioms XuGap.ActualRepairPriorityLaw851.actualAllPriorityTiesNull
#print axioms XuGap.ActualRepairPriorityLaw851.chosenMinSpec
#print axioms XuGap.ActualRepairPriorityLaw851.chosenMinMeasurable
