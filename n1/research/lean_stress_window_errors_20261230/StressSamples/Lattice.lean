import StressSamples.Dovetail
import StressSamples.Ordered

/-! Apply the ordered extraction to the actual correlation functions of the selected lattice family. -/
noncomputable section
open LatticeDag.Sectors
open MeasureTheory Filter Topology Set GoT XuGap LatticeGap LatticeGap.U13
open scoped ContDiff ComplexConjugate InnerProductSpace
open StressReadings
namespace StressSamples

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

variable {T : Theory}
variable {P : Programme}

/-- One true finite correlation per center and step. The period and cutoff indices belong
to the original selected family, with the original order of the word and vacuum divisor. -/
def readAt (P : Programme) (s : Selection P.R) (S : Sampling (P.limit s).T)
    (r : (P.limit s).T.L → Label) (t : Places S) (m i N : ℕ) : ℂ :=
  (P.R.sub s.p s.c s.hp s.hc).corr i N (labelsOf _ r (pair S t.1)) (tests t.2.val m)

def finiteData (P : Programme) (s : Selection P.R) (S : Sampling (P.limit s).T)
    (r : (P.limit s).T.L → Label) (i N : ℕ → ℕ) (t : Places S) (m : ℕ) :=
  readAt P s S r t m (i m) (N m)

def budget (S : Sampling T) (t : Places S) (m : ℕ) :=
  width m * width m ^ (4*(pair S t.1).length)

theorem budget_pos (S : Sampling T) (t : Places S) (m : ℕ) : 0 < budget S t m :=
  mul_pos (width_pos m) (pow_pos (width_pos m) _)

def Within (S : Sampling T) (r : T.L → Label) (A : Schwinger)
    (e : Places S ↪ ℕ) (a : Places S → ℕ → ℂ) : Prop :=
  ∀ m t, e t ≤ m → dist (a t m) (access S r A t m) < budget S t m

theorem within_precise {S : Sampling T} {r : T.L → Label} {A : Schwinger}
    {e : Places S ↪ ℕ} {a : Places S → ℕ → ℂ} (h : Within S r A e a) (t : Places S) :
    Precise (pair S t.1).length (a t) (access S r A t) := by
  rw [precise_iff]
  intro δ hd
  filter_upwards [eventually_ge_atTop (e t),width_zero.eventually (gt_mem_nhds hd)] with m hm hw
  exact (h m t hm).le.trans (mul_le_mul_of_nonneg_right (le_of_lt hw) (pow_pos (width_pos m) _).le)

theorem within_sound {S : Sampling T} {r : T.L → Label} {A : Schwinger}
    {e : Places S ↪ ℕ} {a : Places S → ℕ → ℂ} (h : Within S r A e a) :
    Sound S r A (fun _ => single) a :=
  fun t _ => (single_iff _ _).mpr (within_precise h t)

theorem finite_path (s : Selection P.R) (S : Sampling (P.limit s).T)
    (r : (P.limit s).T.L → Label) (e : Places S ↪ ℕ) (A : ℕ → ℕ) (B : ℕ → ℕ → ℕ) :
    ∃ i N : ℕ → ℕ, StrictMono i ∧ StrictMono N ∧
      (∀ m, A m ≤ i m ∧ B m (i m) ≤ N m) ∧
      Within S r s.S e (finiteData P s S r i N) := by
  obtain ⟨box,h⟩ := sample_limit (P := P) s
  let z := fun (t : Places S) m i => access S r (box i) t m
  have lim := fun (t : Places S) m =>
    h _ (labelsOf _ r (pair S t.1)) t.2 m
  obtain ⟨i,N,hi,hN,step⟩ := together e (readAt P s S r) z (access S r s.S)
    (fun t m => (lim t m).1) (fun t m => (lim t m).2) (budget S) (budget_pos S) A B
  exact ⟨i,N,hi,hN,fun m => ⟨(step m).1,(step m).2.1⟩,fun m => (step m).2.2⟩

#print axioms StressSamples.readAt
#print axioms StressSamples.finiteData
#print axioms StressSamples.budget
#print axioms StressSamples.budget_pos
#print axioms StressSamples.Within
#print axioms StressSamples.within_precise
#print axioms StressSamples.within_sound
#print axioms StressSamples.finite_path

end StressSamples
