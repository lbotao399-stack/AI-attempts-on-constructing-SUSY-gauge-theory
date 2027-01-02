import Su2Exchange.CellSlide
import Su2Construction.TorusMirror

/-! The last nonzero digit of a transverse displacement exposes a link of the fixed tree. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]

open XuGap.Su2Construction.Block XuGap.Su2Construction.Quartic
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open SeaRoots OriginalMeasure OriginalMeasure.Occupied WardGram
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
open scoped Classical Matrix Matrix.L2OpNorm ComplexConjugate
attribute [local instance] slot_nonzero
variable {n : ℕ}
open Network Fine Weighted
variable [NeZero n] {β m : ℝ} {d : Window} {V : Config n} {z : Remaining n → SU2}
variable {s : ℝ} {f : Slot (n*3) → (Remaining n → SU2) → ℝ}
variable {p : I → Site (n*3)} {J N : ℕ} {D : ℝ}
variable {Y : Type} {P : (I → Y) → Remaining n → SU2} {u : Y → ℝ} {R δ : ℝ}


def offset (u : Site 3) (S : Finset (Fin 4)) := ∑ ν ∈ S, (coord u ν).val

def later (μ : Fin 4) := univ.filter fun ν => μ < ν

def transverse (μ : Fin 4) := univ.erase μ

theorem offset_cap (u : Site 3) (μ : Fin 4) : offset u (transverse μ) ≤ 6 := by
  calc
    _ ≤ ∑ _ν ∈ transverse μ, 2 := sum_le_sum fun ν _ => by have h := (coord u ν).isLt; omega
    _ = 6 := by simp [transverse,card_erase_of_mem]

theorem next_digit {u : Site 3} {ν : Fin 4} (hu : coord u ν ≠ 0) :
    coord (retreat u ν) ν ≠ 2 ∧ (coord (retreat u ν) ν).val + 1 = (coord u ν).val := by
  rw [Torus.coord_retreat,if_pos rfl]
  generalize coord u ν = j at *
  fin_cases j <;> first | exact (hu rfl).elim | decide

theorem remove_digit {u : Site 3} {S : Finset (Fin 4)} {ν : Fin 4}
    (hν : ν ∈ S) (hu : coord u ν ≠ 0) :
    offset (retreat u ν) S + 1 = offset u S := by
  unfold offset
  rw [← sum_erase_add S _ hν,← sum_erase_add S (fun i => (coord u i).val) hν,
    Nat.add_assoc,(next_digit hu).2]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [Torus.coord_retreat,if_neg (mem_erase.mp hi).1]

theorem last_digit (u : Site 3) (S : Finset (Fin 4)) :
    (∀ ν ∈ S, coord u ν = 0) ∨
    ∃ ν ∈ S, coord u ν ≠ 0 ∧ (∀ k ∈ S, ν < k → coord u k = 0) ∧
      offset (retreat u ν) S + 1 = offset u S := by
  by_cases h : ∀ ν ∈ S, coord u ν = 0
  · exact Or.inl h
  push_neg at h
  have ht : (S.filter (fun ν => coord u ν ≠ 0)).Nonempty := by
    obtain ⟨ν,hν,h'⟩ := h
    exact ⟨ν,mem_filter.mpr ⟨hν,h'⟩⟩
  obtain ⟨ν,hν,hm⟩ := exists_max_image _ id ht
  obtain ⟨hν,h'⟩ := mem_filter.mp hν
  exact Or.inr ⟨ν,hν,h',fun k hk hlt => by
    by_contra hne
    exact (not_le_of_gt hlt) (hm k (mem_filter.mpr ⟨hk,hne⟩)),remove_digit hν h'⟩

theorem in_tree (u : Site 3) (ν : Fin 4) (h : ∀ k, ν < k → coord u k = 0) :
    cursor u ν (coord u ν) = u := by
  apply Block.coord_ext
  intro k
  fin_cases ν <;> fin_cases k <;> first | rfl | exact (h _ (by decide)).symm

omit [NeZero n] in
theorem tree_edge (V : Config n) (z : Remaining n → SU2) (x : Site n) (u : Site 3) (ν : Fin 4)
    (hu : coord u ν ≠ 2) (h : ∀ k, ν < k → coord u k = 0) :
    slice V z (cells n (x,u),ν) = 1 := by
  have he : (cells n (x,u),ν) = (twig x u ν (coord u ν) hu).val := by
    change _ = (cells n (x,cursor u ν (coord u ν)),ν)
    rw [in_tree u ν h]
  rw [he,slice,rebuild_free,attach_unit _ (on_forest _ _ _ _ _)]

end XuGap.Su2Construction.Exchange
end
