import LatticeDag.Split.Charges.Running
import SectorGap.Discrete
import SectorGap.RealAxis

/-!
# One finite pair on the chosen cuts

A single centered lattice word at each exponential distance.
The names of the chiral pair are allowed. Any other pair even under
lattice parity and of dimension at most three is also allowed.
-/

noncomputable section
open scoped Topology SchwartzMap
open Filter GoT GoT.Theory LatticeGap LatticeDag
open LatticeDag.FieldNodes LatticeDag.Charges LatticeDag.Decay

namespace SectorGap.Probe

variable {tr : Trajectory} {R : Renormalization tr} {S : Schwinger}

def EvenLabel (V : Label) : Prop := V ∈ Label.dim 6 ∧ Symmetry.lpar V = V

def Allowed (n : Names) (V W : Label) : Prop :=
  (V = n.φ ∧ W = n.φb) ∨ (EvenLabel V ∧ EvenLabel W)

def finitePair (R : Renormalization tr) (V W : Label) (f g : Test) (m : ℕ) (z : ℕ × ℕ) : ℂ :=
  ((radius m : ℂ) ^ 2)⁻¹ * R.corr z.1 z.2 ![V,W] ![dilate (radius m) f, dilate (radius m) g]

def pair (S : Schwinger) (V W : Label) (f g : Test) (m : ℕ) : ℂ :=
  ((radius m : ℂ) ^ 2)⁻¹ * S 2 ![V,W] ![dilate (radius m) f, dilate (radius m) g]

def Cut (R : Renormalization tr) (n : Names) : Prop :=
  ∃ V W f g, Allowed n V W ∧ TimeOrdered ![f,g] ∧ Seen boxes (finitePair R V W f g)

/-- Only the indices of each convergent subgrid enter the test. -/
def Paths (R : Renormalization tr) (n : Names) : Prop :=
  ∀ s : Selection R, Cut (R.sub s.p s.c s.hp s.hc) n

/-- A sufficient version with no reference even to convergence. -/
theorem all_paths {n : Names} (p : ∀ (i j : ℕ → ℕ) (hi : StrictMono i) (hj : StrictMono j),
    Cut (R.sub i j hi hj) n) : Paths R n := fun s => p s.p s.c s.hp s.hc

theorem pair_limit (l : LimitIs R S) (V W : Label) {f g : Test} (o : TimeOrdered ![f,g])
    (m : ℕ) : Tendsto (finitePair R V W f g m) boxes (𝓝 (pair S V W f g m)) := by
  obtain ⟨box,e⟩ := l
  obtain ⟨i,j⟩ := e 2 ![V,W] _ (timeOrdered_dilate o (positive m))
  unfold finitePair pair
  apply Tendsto.const_mul
  exact Point.successive i j

theorem cut_iff (l : LimitIs R S) (n : Names) : Cut R n ↔
    ∃ V W f g, Allowed n V W ∧ TimeOrdered ![f,g] ∧ Slow (pair S V W f g) := by
  haveI := boxes_nonempty
  constructor
  · rintro ⟨V,W,f,g,a,o,h⟩
    exact ⟨V,W,f,g,a,o,(seen_iff (pair_limit l V W o)).mp h⟩
  · rintro ⟨V,W,f,g,a,o,h⟩
    exact ⟨V,W,f,g,a,o,(seen_iff (pair_limit l V W o)).mpr h⟩

theorem of_log_lower {P : Programme} {n : Names} (named : Named P n)
    (zero : ∀ s, EnergyZero (P.limit s).T) (lower : LogLower P) : Paths P.R n := by
  intro s
  obtain ⟨f,g,o,run⟩ := lower s (zero s)
  obtain ⟨b,hb,l⟩ := run n.φ n.φb (named s).φ (named s).φb
  refine (cut_iff s.limit n).mpr ⟨n.φ,n.φb,f,g,.inl ⟨rfl,rfl⟩,o,of_log hb ?_⟩
  refine (l.comp towards).congr fun m => ?_
  simp only [Function.comp_apply,pair,radius,Real.log_exp,neg_sq]
  push_cast
  ring

theorem of_running {P : Programme} {n : Names} (named : Named P n)
    (zero : ∀ s, EnergyZero (P.limit s).T) (w : RunningWitness P) : Paths P.R n :=
  of_log_lower named zero (logLower_of_running w)

end SectorGap.Probe

#print axioms SectorGap.Probe.all_paths
#print axioms SectorGap.Probe.pair_limit
#print axioms SectorGap.Probe.cut_iff
#print axioms SectorGap.Probe.of_log_lower
#print axioms SectorGap.Probe.of_running
