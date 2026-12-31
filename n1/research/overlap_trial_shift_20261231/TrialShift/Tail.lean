import TrialShift.Record
import TrialShift.Strip

/-! Use late adjacent pairs along the retained progression. The cutoff threshold may depend on the period. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open LatticeGap LatticeDag LatticeDag.Energy FirstPeriod
open scoped ENNReal

open SlopeSelection Recon Recon.OnePt RealSlopes

namespace TrialShift

variable {F : CouplingFamily} {S : Disk F} {j l K : ℕ} {C : ℝ}

universe u v

def Edge (F : CouplingFamily) (d K : ℕ) (C : ℝ) (i N : ℕ) : Prop :=
  ∀ x ∈ Icc (F.lo+C) F.hi, ∃ y ∈ Icc (x-C) x, (F.tr x).β ((i+1)*d) N =
    (F.tr y).β (i*d) (N+K)

def Late (F : CouplingFamily) (l K : ℕ) (C : ℝ) : Prop :=
  ∀ᶠ i in atTop, ∀ᶠ N in atTop, Edge F (l*K) K C i N

/-- One optional sampling rule. Both trials are chosen before the continuum
of targets. Neither the trial nor the fit is selected in response to x. -/
def ReadPair (F : CouplingFamily) (κ C : ℝ) (d K i N : ℕ) : Prop :=
  ∃ (A : Sample.{u} N) (B : Sample.{v} (N+K)),
    A.reads κ F.lo F.hi (fun x => (F.tr x).β ((i+1)*d) N) ∧
    B.reads κ F.lo F.hi (fun x => (F.tr x).β (i*d) (N+K)) ∧
    A.test B F.lo F.hi C

theorem late_of_samples {κ : ℝ} (hc : 0 < C)
    (r : ∀ᶠ i in atTop, ∀ᶠ N in atTop, ReadPair.{u,v} F κ C (l*K) K i N) : Late F l K C := by
  unfold Late
  filter_upwards [r] with i u
  filter_upwards [u] with N v
  obtain ⟨a,b,p,q,t⟩ := v
  exact fun _ hx => a.compare b p q hc.le t hx

/-- The equality of meshes uses only the side lengths and spacings
in Lattices.twoBoxes, without the coupling conclusion of that lemma. -/
theorem sites (h : Lattices F j l) (i N : ℕ) :
    (F.tr F.lo).size (i+l*K) N = (F.tr F.lo).size i (N+K) := by
  have e1 := (F.tr F.lo).lattice_side (i + l * K) N
  have e2 := (F.tr F.lo).lattice_side i (N + K)
  rw [h.side, h.spacing] at e1 e2
  have e3 : ((((F.tr F.lo).lattice (i + l * K) N).n : ℕ) : ℝ) =
      (((F.tr F.lo).lattice i (N + K)).n : ℕ) := by
    rw [mul_one_div, div_eq_iff (by positivity)] at e1 e2
    rw [e1, e2, mul_add, pow_add, pow_add]
    ring
  exact_mod_cast e3

end TrialShift

#print axioms TrialShift.late_of_samples
#print axioms TrialShift.sites
