import StressSamples.Envelope
import StressSamples.Lattice

/-! A finite list of actual correlations at each step, followed by a single exact reconstruction. -/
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

theorem finite_places (S : Sampling T) (e : Places S ↪ ℕ) (m : ℕ) :
    ({t | e t ≤ m} : Set (Places S)).Finite :=
  (Set.finite_Iic m).preimage e.injective.injOn

def menu (P : Programme) (s : Selection P.R) (S : Sampling (P.limit s).T)
    (r : (P.limit s).T.L → Label) (e : Places S ↪ ℕ)
    (i N : ℕ → ℕ) (t : Places S) (m : ℕ) : ℂ :=
  if e t ≤ m then finiteData P s S r i N t m else 0

theorem menu_floor (s : Selection P.R) (S : Sampling (P.limit s).T)
    (r : (P.limit s).T.L → Label) (e : Places S ↪ ℕ) :
    ∃ b : Floor, ∀ i N, Above b i N → Within S r s.S e (menu P s S r e i N) := by
  obtain ⟨box,h⟩ := sample_limit (P := P) s
  let E := fun m (t : Places S) (u : ℕ × ℕ) =>
    dist (readAt P s S r t m u.1 u.2) (access S r s.S t m) < budget S t m
  have tail (m : ℕ) (t : Places S) : ∀ᶠ u in orderedTail, E m t u := by
    have lim := h _ (labelsOf _ r (pair S t.1)) t.2 m
    exact tail_of_limits lim.1 lim.2 (budget_pos S t m)
  obtain ⟨b,hb⟩ := path_floor e E tail
  refine ⟨b,fun i N hi m t ht => ?_⟩
  rw [menu, if_pos ht]
  exact hb i N hi m t ht

/-- The rule has no Schwinger array or holomorphic kernel as an argument. -/
def testPath (P : Programme) (s : Selection P.R) (S : Sampling (P.limit s).T)
    (r : (P.limit s).T.L → Label) (e : Places S ↪ ℕ) (j : Slot S ↪ ℕ)
    (i N : ℕ → ℕ) : Prop :=
  Tendsto (output S j (fun _ => single) (menu P s S r e i N)) atTop (𝓝 0)

theorem menu_output (tie : P.Tie) (s : Selection P.R)
    (S : Sampling (P.limit s).T) (r : (P.limit s).T.L → Label)
    (e : Places S ↪ ℕ) (j : Slot S ↪ ℕ) :
    ∃ b : Floor, ∀ i N, Above b i N →
      output S j (fun _ => single) (menu P s S r e i N) = observed S r j s.S := by
  obtain ⟨b,h⟩ := menu_floor s S r e
  exact ⟨b,fun i N hi => output_eq tie s (within_sound (h i N hi)) j⟩

theorem path_constant (tie : P.Tie) (s : Selection P.R)
    (hf : Fields (P.limit s).T) (S : Sampling (P.limit s).T)
    {r : (P.limit s).T.L → Label} (hr : Function.RightInverse r (P.limit s).read)
    (e : Places S ↪ ℕ) (j : Slot S ↪ ℕ) :
    ∃ b : Floor, ∀ i N, Above b i N → (testPath P s S r e j i N ↔ StressCharge (P.limit s).T) := by
  obtain ⟨b,h⟩ := menu_output tie s S r e j
  refine ⟨b,fun i N hi => ?_⟩
  rw [testPath,h i N hi]
  exact observed_iff tie s hf S hr j

#print axioms StressSamples.finite_places
#print axioms StressSamples.menu
#print axioms StressSamples.menu_floor
#print axioms StressSamples.testPath
#print axioms StressSamples.menu_output
#print axioms StressSamples.path_constant

end StressSamples
