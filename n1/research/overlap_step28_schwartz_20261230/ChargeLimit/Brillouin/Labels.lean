import ChargeLimit.Brillouin.Symbol

/-! In integer coordinates the actual centered residue representatives form one half-open interval for both parities. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Brillouin

open Matrix
open Propagator (flat fourier eigen momentum)
open FlatDet (reference)
open Bulk (count)
variable {N : ℕ+} {cut : Paper.Lattice N} {k : Paper.Lattice N} {m r t x y : ℝ}
open Annulus (index cell boxes)
open FiniteScreen (closedCube center period_pos)
open Dispersion (phase scalar)
variable {p q : Space}
open Propagator (label)
open FiniteScreen (near center_eq centers_int centers_sum)
variable {i : Fin 4} {z : ℤ}

def side (N : ℕ+) : ℤ := ↑(N.val / 2)

lemma range_int (N : ℕ+) (a : ZMod N.val) :
    -side N ≤ label a ∧ label a < (N.val:ℤ)-side N := by
  have hi := ZMod.val_lt a
  unfold side label
  split <;> omega

lemma unique_label (N : ℕ+) (h : -side N ≤ z) (ht : z < (N.val:ℤ) - side N) :
    label (z : ZMod N.val) = z := by
  obtain ⟨ha,hb⟩ := range_int N (z : ZMod N.val)
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N.val).mp
    (Propagator.label_mod (z : ZMod N.val))
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
  omega

lemma membership (N : ℕ+) (p : Space) :
    p ∈ boxes N ↔ ∀ i, -(side N:ℝ) ≤ p i ∧ p i < (N.val:ℝ) - side N := by
  constructor
  · intro h i
    obtain ⟨k,hk⟩ := mem_iUnion.mp h
    obtain ⟨hl,hu⟩ := range_int N (k i)
    rw [← Annulus.floor_mem hk i] at hl hu
    have ht := Int.le_floor.mp hl
    have hs := Int.floor_lt.mp hu
    push_cast at ht hs
    exact ⟨ht,hs⟩
  intro h
  refine mem_iUnion.mpr ⟨fun i => (⌊p i⌋ : ZMod N.val),?_⟩
  intro i _
  have hh := unique_label N (z:=⌊p i⌋) (Int.le_floor.mpr (by simpa using (h i).1))
    (Int.floor_lt.mpr (by simpa using (h i).2))
  change p i ∈ Ico (label (⌊p i⌋ : ZMod N.val) : ℝ) _
  simp only [hh]
  exact ⟨Int.floor_le _,Int.lt_floor_add_one _⟩

end ChargeLimit.Brillouin
