import PairedWords.Partition
import PairedWords.Singleton

/-! A closed half box for the support of one strict test and a cover by 16 directions of motion. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact LatticeDag.ChargeWitness
variable {tr : Trajectory} {k : ℕ}
variable {D : Notes tr} {i : ℕ} {μ : Fin 4} {δ : ℝ} {p q u v w : Word} {A : Set Label}
open scoped ComplexConjugate
variable {𝒰 : Ultrafilter ℕ}
variable {R : ℝ} {V : Label} {f : Test} {v : E4}

abbrev Direction := Fin 4 → Bool

def below (tr : Trajectory) (i : ℕ) (μ ν : Fin 4) : ℝ :=
  if ν = μ then 0 else -(tr.side i / 2)

def band (tr : Trajectory) (i : ℕ) (μ : Fin 4) (δ : ℝ) : Set E4 :=
  {x | ∀ ν, below tr i μ ν + δ ≤ x ν ∧ x ν ≤ tr.side i / 2 - δ}

theorem size_nonneg (tr : Trajectory) (i : ℕ) : 0 ≤ tr.side i := by
  rw [← tr.lattice_side i 0]
  exact mul_nonneg (Nat.cast_nonneg _) (tr.a_pos _).le

theorem band_closed : IsClosed (band tr i μ δ) := by
  rw [band,Set.setOf_forall]
  refine isClosed_iInter fun ν => ?_
  have c : Continuous (fun x : E4 => x ν) := (EuclideanSpace.proj ν).continuous
  exact (isClosed_le continuous_const c).inter (isClosed_le c continuous_const)

theorem strict_mark :
    Strict tr i μ δ A [(V,f)] ↔ V ∈ A ∧ tsupport f ⊆ band tr i μ δ := by
  have hn := size_nonneg tr i
  simp only [Strict,Inside,List.forall_mem_singleton,List.pairwise_singleton,and_true]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · rintro ⟨h,h'⟩ x hx ν
    obtain ⟨hl,hu⟩ := abs_le.mp (h x hx ν)
    refine ⟨?_,hu⟩
    by_cases e : ν = μ
    · subst ν
      simpa [below] using h' x hx
    · rw [below,if_neg e]; linarith
  · intro hb
    constructor
    · intro x hx ν
      obtain ⟨hl,hu⟩ := hb hx ν
      refine abs_le.mpr ⟨?_,hu⟩
      unfold below at hl
      split at hl <;> linarith
    · intro x hx
      simpa [below] using (hb hx μ).1

def room (tr : Trajectory) (i : ℕ) (μ : Fin 4) (R : ℝ) (s : Direction) : Set E4 :=
  {x | ∀ ν, if s ν then x ν < tr.side i / 2 - 2 * R else below tr i μ ν + 2 * R < x ν}

theorem room_open (s : Direction) : IsOpen (room tr i μ R s) := by
  rw [room,Set.setOf_forall]
  refine isOpen_iInter_of_finite fun ν => ?_
  have c : Continuous (fun x : E4 => x ν) := (EuclideanSpace.proj ν).continuous
  by_cases e : s ν = true
  · simp only [if_pos e]
    exact isOpen_lt c continuous_const
  · simp only [if_neg e]
    exact isOpen_lt continuous_const c

theorem rooms (h : 8 * R < tr.side i) (x : E4) :
    x ∈ ⋃ s, room tr i μ R s := by
  refine Set.mem_iUnion.mpr ⟨fun ν => decide (x ν < tr.side i / 2 - 2 * R),fun ν => ?_⟩
  simp only [decide_eq_true_eq]
  split
  · assumption
  · have := size_nonneg tr i
    unfold below
    split <;> linarith

#print axioms PairedWords.Direction
#print axioms PairedWords.below
#print axioms PairedWords.band
#print axioms PairedWords.size_nonneg
#print axioms PairedWords.band_closed
#print axioms PairedWords.strict_mark
#print axioms PairedWords.room
#print axioms PairedWords.room_open
#print axioms PairedWords.rooms

end PairedWords
end
