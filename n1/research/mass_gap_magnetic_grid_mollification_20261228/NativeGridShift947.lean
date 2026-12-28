import XuGap.NativeGridStep947
namespace XuGap.NativeGridShift947
noncomputable section
open Set MeasureTheory
open scoped BigOperators ENNReal
open XuGap.NativeGridCells947 XuGap.NativeGridStep947

variable {E:Type*} [NormedAddCommGroup E]

def nextSite (n:ℕ) (hn:0 < n) (i:Fin 4) (j:Site n) : Site n :=
  Function.update j i ⟨((j i).val+1)%n,Nat.mod_lt _ hn⟩

def periodicIndex (n:ℕ) (hn:0 < n) (x:Position) : Site n :=
  fun i=>⟨(⌊(n:ℝ)*x i⌋ % (n:ℤ)).toNat,by
    have h0:=Int.emod_nonneg ⌊(n:ℝ)*x i⌋ (show (n:ℤ)≠0 by omega)
    have h1:=Int.emod_lt_of_pos ⌊(n:ℝ)*x i⌋ (show (0:ℤ)<n by omega)
    omega⟩

def periodicStep (n:ℕ) (hn:0 < n) (v:Site n→E) (x:Position) : E :=
  v (periodicIndex n hn x)

theorem periodicIndex_on_cell (n:ℕ) (hn:0 < n) (j:Site n) (x:Position) (hx:x∈gridCell n j) :
    periodicIndex n hn x=j := by
  have hn' : 0<(n:ℝ):=by exact_mod_cast hn
  funext i
  apply Fin.ext
  have h:=mem_univ_pi.mp hx i
  change (periodicIndex n hn x i).val=(j i).val
  have hf : ⌊(n:ℝ)*x i⌋=((j i).val:ℤ) := by
    apply Int.floor_eq_iff.mpr
    constructor
    · unfold corner at h
      simpa [mul_comm] using (div_le_iff₀ hn').mp h.1
    · unfold corner at h
      rw [←add_div] at h
      simpa [mul_comm,Int.cast_natCast] using (lt_div_iff₀ hn').mp h.2
  have hlt : ((j i).val:ℤ)<(n:ℤ) := by exact_mod_cast (j i).isLt
  simp [periodicIndex,hf,Int.emod_eq_of_lt (Int.natCast_nonneg _) hlt]

theorem periodicStep_on_cell (n:ℕ) (hn:0 < n) (v:Site n→E) (j:Site n) (x:Position) (hx:x∈gridCell n j) :
    periodicStep n hn v x=step n v x := by
  rw [step_on_cell n hn v j x hx,periodicStep,periodicIndex_on_cell n hn j x hx]

def shiftCoord (i:Fin 4) (s:ℝ) (x:Position) : Position := Function.update x i (x i+s)

def crossingCell (n:ℕ) (i:Fin 4) (s:ℝ) (j:Site n) : Set Position :=
  univ.pi (fun k=>Ico (corner n j k+(if k=i then 1/(n:ℝ)-s else 0)) (corner n j k+1/(n:ℝ)))

theorem crossingCell_mem (n:ℕ) (i:Fin 4) (s:ℝ) (j:Site n) (x:Position) (hx:x∈gridCell n j) :
    x∈crossingCell n i s j ↔ corner n j i+1/(n:ℝ)-s≤x i := by
  rw [crossingCell,mem_univ_pi]
  constructor
  · intro h
    have hh:=(h i).1
    simp only [if_pos rfl,if_true] at hh
    exact (by linarith only [hh] : corner n j i+1/(n:ℝ)-s≤x i)
  · intro h k
    have hk:=mem_univ_pi.mp hx k
    by_cases hki:k=i
    · subst k
      simp only [if_pos rfl]
      exact ⟨by simpa only [if_true,add_sub_assoc] using h,hk.2⟩
    · simpa [hki] using hk

theorem crossingCell_subset (n:ℕ) (i:Fin 4) (s:ℝ) (hs:s≤1/(n:ℝ)) (j:Site n) :
    crossingCell n i s j⊆gridCell n j := by
  intro x hx
  rw [crossingCell,mem_univ_pi] at hx
  rw [gridCell,mem_univ_pi]
  intro k
  have hh:=hx k
  by_cases hki:k=i
  · subst k
    simp only [if_pos rfl] at hh
    exact ⟨by have h:=hh.1; simp only [if_true] at h; linarith only [h,hs],hh.2⟩
  · simpa [hki] using hh

theorem crossingCell_measure (n:ℕ) (hn:0 < n) (i:Fin 4) (s:ℝ)
    (_hs:0≤s) (hs':s≤1/(n:ℝ)) (j:Site n) :
    unitMeasure (crossingCell n i s j)=ENNReal.ofReal s*(ENNReal.ofReal (1/(n:ℝ)))^3 := by
  unfold unitMeasure
  have hmeas : MeasurableSet (crossingCell n i s j) := MeasurableSet.pi (Set.to_countable _) (fun _ _=>measurableSet_Ico)
  rw [Measure.restrict_apply hmeas,
    inter_eq_left.mpr ((crossingCell_subset n i s hs' j).trans (gridCell_subset n hn j))]
  unfold crossingCell
  rw [Real.volume_pi_Ico]
  have he (k:Fin 4) : corner n j k+1/(n:ℝ)-(corner n j k+(if k=i then 1/(n:ℝ)-s else 0)) =
      if k=i then s else 1/(n:ℝ) := by
    split <;> ring
  simp_rw [he,apply_ite ENNReal.ofReal]
  rw [←Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [if_pos rfl]
  congr 1
  rw [Finset.prod_congr rfl (fun k hk=>if_neg (Finset.ne_of_mem_erase hk)),Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin]

end
end XuGap.NativeGridShift947
#print axioms XuGap.NativeGridShift947.periodicIndex_on_cell
#print axioms XuGap.NativeGridShift947.periodicStep_on_cell
#print axioms XuGap.NativeGridShift947.crossingCell_mem
#print axioms XuGap.NativeGridShift947.crossingCell_subset
#print axioms XuGap.NativeGridShift947.crossingCell_measure
