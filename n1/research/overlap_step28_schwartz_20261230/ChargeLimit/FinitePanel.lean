import ChargeLimit.AtomicPanel
import ChargeLimit.CutoffOdd
import ChargeLimit.Diagonal
import ChargeLimit.LimitReflection

/-! The local distribution bound is equivalent to checking a finite
set of test functions at each cutoff, with constants fixed before
the cutoff. The test indices can depend on the grid but not on the
expectation values, coupling, labels or renormalization matrix. -/
noncomputable section
open Paper Filter
namespace ChargeLimit.Ordered.Panel
open Reflection
variable {k : ℕ} (L : Regulators)

def grid (N : ℕ+) (a : ℝ) (k : ℕ) (x : Fin k → Lattice N) : Points k :=
  fun i => position a (x i)

def Check (N : ℕ+) (a : ℝ) (D : Data) (l : Fin k → Paper.Field) (n : ℕ)
    (J : Jets) (M : ℕ) : Prop :=
  ∀ i ∈ probes n J (grid N a k),
    ‖D.get l (sampleAt k n i).val‖ ≤ bill (insert (0,0) J) M (sampleAt k n i)

def weights (l : Fin k → Paper.Field) (m : ℕ) (x : Fin k → Lattice (L.N m)) :=
  (L.a m:ℂ)^(4*k) * Paper.expectation (L.β m) L.c (Finite.letters (L.Z m) l x)

lemma atomic (l : Fin k → Paper.Field) (n m i : ℕ) :
    (raw L m).get l (sampleAt k n i).val =
      evaluate n (grid (L.N m) (L.a m) k) (weights L l m) i := by
  unfold raw Regulators.correlation latticeCorrelation evaluate
  refine Finset.sum_congr rfl fun x _ => ?_
  exact mul_right_comm ((L.a m:ℂ)^(4*k)) ((sampleAt k n i).val (grid (L.N m) (L.a m) k x))
    (Paper.expectation (L.β m) L.c (Finite.letters (L.Z m) l x))

lemma check_all {L : Regulators} {l : Fin k → Paper.Field} {m n M : ℕ} {J : Jets}
    (h : Check (L.N m) (L.a m) (raw L m) l n J M) (f : localTests k n) :
    ‖L.restrict l n m f‖ ≤ bill (insert (0,0) J) (2*M) f := by
  refine (sample_dense k n).induction_on f (isClosed_le
    (L.restrict l n m).continuous.norm (bill_continuous _ _)) ?_
  intro i
  change ‖(raw L m).get l (sampleAt k n i).val‖ ≤ _
  rw [atomic,bill,Nat.cast_mul,Nat.cast_ofNat]
  refine controls n J _ _ _ (Nat.cast_nonneg M) ?_ i
  intro j hj
  rw [← atomic]
  exact h j hj

def FiniteBounds : Prop := ∀ {k : ℕ} (l : Fin k → Paper.Field) (n : ℕ),
  ∃ (J : Jets) (M : ℕ), ∀ᶠ m in atTop, Check (L.N m) (L.a m) (raw L m) l n J M

lemma enlarge (J : Jets) (M : ℕ) {n : ℕ} (f : localTests k n) :
    bill J M f ≤ bill (insert (0,0) J) M f :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_insert _ _) (fun _ _ _ => apply_nonneg _ _)) (Nat.cast_nonneg _)

theorem finite_bounds_iff : FiniteBounds L ↔ L.SampleBounds := by
  constructor
  · intro h k l n
    obtain ⟨J,M,hc⟩ := h l n
    apply sampleBound_iff.mpr
    intro f
    obtain ⟨C,_,ht⟩ := bound_eventually (hc.mono fun _ hm => check_all hm f)
    exact ⟨C,ht⟩
  intro h k l n
  obtain ⟨J,M,hh⟩ := h l n
  exact ⟨J,M,Eventually.of_forall fun m i _ => (hh i m).trans (enlarge J M _)⟩

end ChargeLimit.Ordered.Panel
