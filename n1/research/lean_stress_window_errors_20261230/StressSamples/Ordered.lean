import StressSamples.Identify

/-! Each occurrence of a word may use its own readings, including at a repeated label list. -/
noncomputable section
open LatticeDag.Sectors
open MeasureTheory Filter Topology Set GoT XuGap LatticeGap LatticeGap.U13
open scoped ContDiff ComplexConjugate InnerProductSpace
open StressReadings
namespace StressSamples

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

variable {T : Theory}
open scoped Classical

def Sound (S : Sampling T) (r : T.L → Label) (A : Schwinger)
    (p : Places S → Schedule) (a : Places S → ℕ → ℂ) : Prop :=
  ∀ t : Places S, 0 < (pair S t.1).length →
    Stable (pair S t.1).length (p t) (a t) (access S r A t)

def entry (S : Sampling T) (p : Places S → Schedule) (a : Places S → ℕ → ℂ)
    (q : Terms S) (m : ℕ) : ℂ :=
  if 0 < (pair S q).length then
    traceValue (fun x => p ⟨q,x⟩) (fun x => a ⟨q,x⟩) (wordTest T (pair S q)) (width m)
  else 1

theorem entry_eq {P : Programme} (tie : P.Tie) (s : Selection P.R)
    {S : Sampling (P.limit s).T} {r : (P.limit s).T.L → Label}
    {p : Places S → Schedule} {a : Places S → ℕ → ℂ} (h : Sound S r s.S p a)
    (q : Terms S) (m : ℕ) :
    entry S p a q m = value (P.limit s).T s.S r (pair S q) m := by
  unfold entry value
  split
  · rename_i pos
    exact trace_eq (fun x => h ⟨q,x⟩ pos) (euclidean_fits tie s (labelsOf _ r (pair S q)) pos) _ (width_pos _)
  · rfl

def rowValue (S : Sampling T) (p : Places S → Schedule) (a : Places S → ℕ → ℂ)
    (i : Slot S) (m : ℕ) : ℝ :=
  ‖∑ l ∈ (row S i).support.attach, ∑ l' ∈ (row S i).support.attach,
    (conj (row S i l'.val) * row S i l.val) * entry S p a ⟨i,l,l'⟩ m‖

theorem row_eq {P : Programme} (tie : P.Tie) (s : Selection P.R)
    {S : Sampling (P.limit s).T} {r : (P.limit s).T.L → Label}
    {p : Places S → Schedule} {a : Places S → ℕ → ℂ} (h : Sound S r s.S p a)
    (i : Slot S) (m : ℕ) :
    rowValue S p a i m = estimate S s.S r i m := by
  simp only [rowValue, estimate, form, entry_eq tie s h, pair]
  congr 1
  let f := fun l l' => (conj (row S i l') * row S i l) *
    value (P.limit s).T s.S r (adj _ l' ++ l) m
  let b := (row S i).support
  calc
    _ = ∑ l ∈ b.attach, ∑ l' ∈ b, f l.val l' :=
      Finset.sum_congr rfl fun l _ => Finset.sum_attach b (f l.val)
    _ = _ := Finset.sum_attach b (fun l => ∑ l' ∈ b, f l l')

def output (S : Sampling T) (e : Slot S ↪ ℕ) (p : Places S → Schedule)
    (a : Places S → ℕ → ℂ) := serial e (rowValue S p a)

theorem output_eq {P : Programme} (tie : P.Tie) (s : Selection P.R)
    {S : Sampling (P.limit s).T} {r : (P.limit s).T.L → Label}
    {p : Places S → Schedule} {a : Places S → ℕ → ℂ} (h : Sound S r s.S p a)
    (e : Slot S ↪ ℕ) :
    output S e p a = observed S r e s.S := by
  unfold output observed
  exact congrArg (serial e) (funext fun i => funext fun m => row_eq tie s h i m)

#print axioms StressSamples.Sound
#print axioms StressSamples.entry
#print axioms StressSamples.entry_eq
#print axioms StressSamples.rowValue
#print axioms StressSamples.row_eq
#print axioms StressSamples.output
#print axioms StressSamples.output_eq

end StressSamples
