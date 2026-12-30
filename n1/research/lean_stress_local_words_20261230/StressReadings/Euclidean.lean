import StressReadings.Uniqueness
import LatticeGap.Nodes

/-! The selected Euclidean data determine the holomorphic kernel on the tube. -/
noncomputable section
open MeasureTheory Filter Topology Set GoT LatticeGap
open scoped ContDiff ComplexConjugate InnerProductSpace
namespace StressReadings

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {k : ℕ}
/-- Only this part of the Schwinger array is used at one length and label list. -/
abbrev Data (k : ℕ) := ↥(centers k) → ℕ → ℂ

def sample (S : Schwinger) (V : Fin k → Label) : Data k :=
  fun x m => S k V (tests x.val m)

/-- Equality at all sufficiently small radii is enough. The lower index may depend on the center. -/
def Fits (a : Data k) (F : Kernel k) : Prop :=
  DifferentiableOn ℂ F (tube k) ∧
    ∀ x : ↥(centers k), ∀ᶠ m in atTop, smear F (tests x.val m) = a x m

def recover (a : Data k) : Kernel k := Classical.epsilon (Fits a)

theorem recover_fits {a : Data k} {F : Kernel k} (p : Fits a F) : Fits a (recover a) :=
  Classical.epsilon_spec (show ∃ G, Fits a G from ⟨F,p⟩)

theorem fits_unique {a : Data k} {F G : Kernel k} (p : Fits a F) (q : Fits a G) :
    EqOn F G (tube k) := by
  apply (window_iff p.1 q.1).mpr
  intro x hx
  exact ((p.2 ⟨x,hx⟩).and (q.2 ⟨x,hx⟩)).frequently.mono fun m hm => hm.1.trans hm.2.symm

theorem euclidean_fits {P : Programme} (tie : P.Tie) (s : Selection P.R) (V : Fin k → Label) (hk : 0 < k) :
    Fits (sample s.S V) ((P.limit s).W k V) := by
  cases k with
  | zero => omega
  | succ n =>
    exact ⟨(tie.continues s _ V).1, fun x => Eventually.of_forall fun m =>
      (tie.euclidean s n V _ (ordered ((centers_spec _).1 x.property) m)).symm⟩

theorem recover_eq {P : Programme} (tie : P.Tie) (s : Selection P.R) (V : Fin k → Label) (hk : 0 < k) :
    EqOn (recover (sample s.S V)) ((P.limit s).W k V) (tube k) :=
  fits_unique (recover_fits (euclidean_fits tie s V hk)) (euclidean_fits tie s V hk)

/-- Same selected order as in the original lattice limit. The cutoff limit is taken first. -/
theorem sample_limit {P : Programme} (s : Selection P.R) :
    ∃ box : ℕ → Schwinger, ∀ (d : ℕ) (V : Fin d → Label) (x : ↥(centers d)) (m : ℕ),
      (∀ᶠ i in atTop, Tendsto
        (fun N => (P.R.sub s.p s.c s.hp s.hc).corr i N V (tests x.val m)) atTop
        (𝓝 (sample (box i) V x m))) ∧
      Tendsto (fun i => sample (box i) V x m) atTop (𝓝 (sample s.S V x m)) := by
  obtain ⟨box, h⟩ := s.limit
  exact ⟨box, fun d V x m => h d V _ (ordered ((centers_spec d).1 x.property) m)⟩

#print axioms StressReadings.Data
#print axioms StressReadings.sample
#print axioms StressReadings.Fits
#print axioms StressReadings.recover
#print axioms StressReadings.recover_fits
#print axioms StressReadings.fits_unique
#print axioms StressReadings.euclidean_fits
#print axioms StressReadings.recover_eq
#print axioms StressReadings.sample_limit

end StressReadings
