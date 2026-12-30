import StressReadings.Form
import StressReadings.Convergence

/-! The measured label lists and centers form a countable set, even for uncountable field labels. -/
noncomputable section
open LatticeDag.Sectors
open MeasureTheory Filter Topology Set GoT XuGap LatticeGap LatticeGap.U13
open scoped ContDiff ComplexConjugate InnerProductSpace
namespace StressReadings

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

variable {T : Theory}
abbrev Terms (S : Sampling T) :=
  Σ i : Slot S, ↥(row S i).support × ↥(row S i).support

def pair (S : Sampling T) (q : Terms S) : StringOf T :=
  adj T q.2.2.val ++ q.2.1.val

abbrev Places (S : Sampling T) :=
  Σ q : Terms S, ↥(centers (pair S q).length)

theorem places_countable (S : Sampling T) : Countable (Places S) := by
  letI : ∀ k, Countable ↥(centers k) := fun k => (centers_spec k).2.1.to_subtype
  unfold Places Terms
  infer_instance

def access (S : Sampling T) (r : T.L → Label) (A : Schwinger) (p : Places S) (m : ℕ) :=
  sample A (labelsOf T r (pair S p.1)) p.2 m

theorem replace_data {k : ℕ} {a b : Data k} {F : Kernel k}
    (fit : Fits a F) (h : ∀ x, ∀ᶠ m in atTop, a x m = b x m) :
    EqOn (recover a) (recover b) (tube k) := by
  have h' : Fits b F :=
    ⟨fit.1,fun x => ((fit.2 x).and (h x)).mono fun _ e => e.1.trans e.2⟩
  exact (fits_unique (recover_fits fit) fit).trans (fits_unique h' (recover_fits h'))

theorem replace_value {P : Programme} (tie : P.Tie) (s : Selection P.R)
    (r : (P.limit s).T.L → Label) (l : StringOf (P.limit s).T) {B : Schwinger}
    (h : ∀ x, ∀ᶠ m in atTop, sample s.S (labelsOf _ r l) x m = sample B (labelsOf _ r l) x m)
    (n : ℕ) :
    value (P.limit s).T s.S r l n = value (P.limit s).T B r l n := by
  unfold value
  split
  · rename_i hl
    have e := replace_data (euclidean_fits tie s _ hl) h
    unfold boundary
    congr 1
    funext x
    rw [e (shifted_mem x (width_pos n))]
  · rfl

def observed (S : Sampling T) (r : T.L → Label) (e : Slot S ↪ ℕ) (A : Schwinger) :=
  serial e (estimate S A r)

/-- No Tie or field hypotheses on the substituted array are needed. -/
theorem observed_replace {P : Programme} (tie : P.Tie) (s : Selection P.R)
    (S : Sampling (P.limit s).T) (r : (P.limit s).T.L → Label) (e : Slot S ↪ ℕ)
    {B : Schwinger} (h : ∀ p, ∀ᶠ m in atTop, access S r s.S p m = access S r B p m) :
    observed S r e s.S = observed S r e B := by
  unfold observed
  apply congrArg (serial e)
  funext i n
  unfold estimate form
  congr 1
  refine Finset.sum_congr rfl fun l hl => Finset.sum_congr rfl fun l' hl' => ?_
  congr 1
  exact replace_value tie s r (adj _ l' ++ l) (fun x => h ⟨⟨i,⟨l,hl⟩,⟨l',hl'⟩⟩,x⟩) n

#print axioms StressReadings.Terms
#print axioms StressReadings.pair
#print axioms StressReadings.Places
#print axioms StressReadings.places_countable
#print axioms StressReadings.access
#print axioms StressReadings.replace_data
#print axioms StressReadings.replace_value
#print axioms StressReadings.observed
#print axioms StressReadings.observed_replace

end StressReadings
