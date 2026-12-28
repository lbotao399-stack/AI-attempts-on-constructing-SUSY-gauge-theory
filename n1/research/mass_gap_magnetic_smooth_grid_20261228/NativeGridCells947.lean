import Mathlib
namespace XuGap.NativeGridCells947
noncomputable section
open Set MeasureTheory
open scoped BigOperators ENNReal

abbrev Position := Fin 4→ℝ
abbrev Site (n:ℕ) := Fin 4→Fin n

def corner (n:ℕ) (j:Site n) (i:Fin 4) : ℝ := (j i).val/(n:ℝ)

def gridCell (n:ℕ) (j:Site n) : Set Position :=
  univ.pi (fun i=>Ico (corner n j i) (corner n j i+1/(n:ℝ)))

def unitCell : Set Position := univ.pi (fun _=>Ico (0:ℝ) 1)

def unitMeasure : Measure Position := volume.restrict unitCell

theorem gridCell_measurable (n:ℕ) (j:Site n) : MeasurableSet (gridCell n j) :=
  MeasurableSet.pi (Set.to_countable _) (fun _ _=>measurableSet_Ico)

theorem gridCell_subset (n:ℕ) (hn:0 < n) (j:Site n) : gridCell n j⊆unitCell := by
  intro x hx
  rw [gridCell,mem_univ_pi] at hx
  rw [unitCell,mem_univ_pi]
  intro i
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hj : ((j i).val:ℝ)+1≤n := by exact_mod_cast (Nat.succ_le_of_lt (j i).isLt)
  have hl : 0≤corner n j i := by unfold corner; positivity
  have hu : corner n j i+1/(n:ℝ)≤1 := by
    unfold corner
    rw [←add_div]
    exact (div_le_iff₀ hn').mpr (by simpa only [one_mul] using hj)
  exact ⟨hl.trans (hx i).1,(hx i).2.trans_le hu⟩

/-- Each actual half-open native cell has exactly n^-4 physical
volume, not just an asymptotic measure estimate. -/
theorem gridCell_volume (n:ℕ) (_hn:0 < n) (j:Site n) :
    volume (gridCell n j)= (ENNReal.ofReal (1/(n:ℝ)))^4 := by
  unfold gridCell
  rw [Real.volume_pi_Ico]
  simp only [add_sub_cancel_left,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem unitMeasure_probability : IsProbabilityMeasure unitMeasure := by
  refine ⟨?_⟩
  unfold unitMeasure unitCell
  rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_pi_Ico]
  norm_num

theorem gridCell_unit_measure (n:ℕ) (hn:0 < n) (j:Site n) :
    unitMeasure (gridCell n j)= (ENNReal.ofReal (1/(n:ℝ)))^4 := by
  unfold unitMeasure
  rw [Measure.restrict_apply (gridCell_measurable n j),inter_eq_left.mpr (gridCell_subset n hn j),
    gridCell_volume n hn j]

/-- Unique grid box for every point of the original half-open unit cube,
using the native integer floor and no measurable-choice approximation. -/
theorem gridCell_cover (n:ℕ) (hn:0 < n) (x:Position) (hx:x∈unitCell) :
    ∃ j:Site n,x∈gridCell n j := by
  rw [unitCell,mem_univ_pi] at hx
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hfl0 (i:Fin 4) : 0≤⌊(n:ℝ)*x i⌋ := Int.floor_nonneg.mpr (mul_nonneg hn'.le (hx i).1)
  have hfln (i:Fin 4) : ⌊(n:ℝ)*x i⌋<(n:ℤ) := by
    apply Int.floor_lt.mpr
    push_cast
    nlinarith [(hx i).2]
  let j : Site n := fun i=>⟨⌊(n:ℝ)*x i⌋.toNat,by have h0:=hfl0 i; have hN:=hfln i; omega⟩
  refine ⟨j,?_⟩
  rw [gridCell,mem_univ_pi]
  intro i
  have hj : ((j i).val:ℝ)=((⌊(n:ℝ)*x i⌋:ℤ):ℝ) := by
    dsimp [j]
    exact_mod_cast (Int.toNat_of_nonneg (hfl0 i))
  change corner n j i≤x i ∧ x i<corner n j i+1/(n:ℝ)
  unfold corner
  rw [hj,←add_div]
  constructor
  · apply (div_le_iff₀ hn').mpr
    simpa [mul_comm] using Int.floor_le ((n:ℝ)*x i)
  · apply (lt_div_iff₀ hn').mpr
    simp [mul_comm]

theorem gridCell_unique (n:ℕ) (hn:0 < n) (x:Position) (j k:Site n)
    (hj:x∈gridCell n j) (hk:x∈gridCell n k) : j=k := by
  rw [gridCell,mem_univ_pi] at hj hk
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  funext i
  apply Fin.ext
  have hj' := hj i
  have hk' := hk i
  unfold corner at hj' hk'
  rw [←add_div] at hj' hk'
  have ha := (div_le_iff₀ hn').mp hj'.1
  have hb := (lt_div_iff₀ hn').mp hj'.2
  have hc := (div_le_iff₀ hn').mp hk'.1
  have hd := (lt_div_iff₀ hn').mp hk'.2
  have h1 : ((j i).val:ℝ)<(k i).val+1 := ha.trans_lt hd
  have h2 : ((k i).val:ℝ)<(j i).val+1 := hc.trans_lt hb
  have h1n : (j i).val < (k i).val+1 := by exact_mod_cast h1
  have h2n : (k i).val < (j i).val+1 := by exact_mod_cast h2
  omega

theorem gridCell_corner_distance (n:ℕ) (hn:0 < n) (j:Site n) (x:Position) (hx:x∈gridCell n j) :
    ‖x-corner n j‖≤1/(n:ℝ) := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have h := (mem_univ_pi.mp hx) i
  change |x i-corner n j i|≤1/(n:ℝ)
  rw [abs_of_nonneg (sub_nonneg.mpr h.1)]
  linarith [h.2]

end
end XuGap.NativeGridCells947
#print axioms XuGap.NativeGridCells947.gridCell_measurable
#print axioms XuGap.NativeGridCells947.gridCell_subset
#print axioms XuGap.NativeGridCells947.gridCell_volume
#print axioms XuGap.NativeGridCells947.unitMeasure_probability
#print axioms XuGap.NativeGridCells947.gridCell_unit_measure
#print axioms XuGap.NativeGridCells947.gridCell_cover
#print axioms XuGap.NativeGridCells947.gridCell_unique
#print axioms XuGap.NativeGridCells947.gridCell_corner_distance
