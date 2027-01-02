import Su2Network.Diagonal
import Mathlib.Analysis.Analytic.IteratedFDeriv

/-! One half of the exponential rate will pay for summing over the trace slot. The other half controls all ordered label derivatives. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Network
open XuGap.Su2Construction.Scalar
open XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Weighted
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

abbrev Words (n : ℕ) := (k : ℕ) × (Fin k → Label n)
def encode (L : List (Label n)) : Words n := ⟨L.length,L.get⟩
def letters (w : Words n) := List.ofFn w.2

@[simp] theorem decode (L : List (Label n)) : letters (encode L) = L := List.ofFn_get _

@[simp] theorem letters_length (w : Words n) : (letters w).length = w.1 := List.length_ofFn

/-- The minimum cost of a closed connected network visiting this support. A visited positive
link costs one unit in addition to the walk between tail sites. This charge dominates the
length of a connecting tree on all link endpoints. -/
def extent (L : List (Label n)) : ℕ :=
  sInf {k : ℕ | ∃ (x : Site n) (w : List (Label n)),
    (∀ a, a ∈ w ↔ a ∈ L) ∧ walk x w x = k}

theorem extent_le (L : List (Label n)) (x : Site n) : extent L ≤ walk x L x :=
  Nat.sInf_le ⟨x,L,fun _ => Iff.rfl,rfl⟩

theorem extent_realized [NeZero n] (L : List (Label n)) :
    ∃ (x : Site n) (w : List (Label n)), (∀ a, a ∈ w ↔ a ∈ L) ∧ walk x w x = extent L := by
  exact Nat.sInf_mem (s:={k : ℕ | ∃ (x : Site n) (w : List (Label n)),
    (∀ a, a ∈ w ↔ a ∈ L) ∧ walk x w x = k}) ⟨_,0,L,fun _ => Iff.rfl,rfl⟩

theorem extent_congr {L K : List (Label n)} (h : ∀ a, a ∈ L ↔ a ∈ K) :
    extent L = extent K := by
  unfold extent
  simp_rw [h]

variable {k : ℕ}

theorem support_perm (v : Fin k → Label n) (σ : Equiv.Perm (Fin k)) (a : Label n) :
    a ∈ List.ofFn (v ∘ σ) ↔ a ∈ List.ofFn v := by
  simp only [List.mem_ofFn,Function.comp_apply]
  exact ⟨fun ⟨i,h⟩ => ⟨σ i,h⟩,fun ⟨i,h⟩ => ⟨σ.symm i,by simpa using h⟩⟩

def toll (d : Window) (w : Words n) : ℝ :=
  d.radius ^ w.1 * Real.exp (d.rate / 2 * extent (letters w))

def marked (d : Window) (a : Label n) (w : Words n) :=
  if a ∈ letters w then toll d w else 0

theorem toll_lower (d : Window) (w : Words n) : d.radius ^ w.1 ≤ toll d w := by
  have hr := d.radius_pos
  have ht := d.rate_pos
  exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))

theorem toll_pos (d : Window) (w : Words n) : 0 < toll d w :=
  (pow_pos d.radius_pos _).trans_le (toll_lower d w)

theorem marked_nonneg (d : Window) (a : Label n) (w : Words n) : 0 ≤ marked d a w := by
  unfold marked
  split
  · exact (toll_pos _ _).le
  exact le_rfl

theorem marked_perm (d : Window) (a : Label n) (v : Fin k → Label n) (σ : Equiv.Perm (Fin k)) :
    marked d a ⟨k,v ∘ σ⟩ = marked d a ⟨k,v⟩ := by
  simp only [marked,toll,letters,support_perm,extent_congr (support_perm v σ)]

end XuGap.Su2Construction.Network
end
