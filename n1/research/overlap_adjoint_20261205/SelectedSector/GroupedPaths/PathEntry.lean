import GroupedPaths.LengthMoments
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! One numerical path expansion on a common set of fields. The unsigned summable envelope is taken before field evaluation. A repeated occurrence is a separate term even if its value coincides with another. -/
namespace XuGap.GroupedPaths
noncomputable section
open scoped BigOperators

structure Entry (Ω : Type) (α : ℝ) where
  Path : Type
  value : Ω → Path → ℂ
  length : Path → ℝ
  bound : Path → ℝ
  len : ∀ p, 0 ≤ length p
  nn : ∀ p, 0 ≤ bound p
  controls : ∀ x p, ‖value x p‖ ≤ bound p
  finite : Summable (fun p => Real.exp (α * length p) * bound p)

variable {Ω I : Type} {α : ℝ} (A : Entry Ω α)

def Entry.weight (p : A.Path) := Real.exp (α * A.length p) * A.bound p
def Entry.total := ∑' p, A.weight p
def Entry.read (x : Ω) := ∑' p, A.value x p

theorem Entry.weight_nn (p : A.Path) : 0 ≤ A.weight p :=
  mul_nonneg (Real.exp_pos _).le (A.nn p)

theorem Entry.total_nn : 0 ≤ A.total := tsum_nonneg A.weight_nn

theorem Entry.weighted (ha : 0 ≤ α) (x : Ω) (p : A.Path) :
    ‖A.value x p‖ ≤ A.weight p :=
  (A.controls x p).trans (le_mul_of_one_le_left (A.nn p)
    (Real.one_le_exp_iff.mpr (mul_nonneg ha (A.len p))))

theorem Entry.summable (ha : 0 ≤ α) (x : Ω) : Summable (A.value x) :=
  Summable.of_norm_bounded A.finite (A.weighted ha x)

theorem Entry.read_le (ha : 0 ≤ α) (x : Ω) : ‖A.read x‖ ≤ A.total :=
  (norm_tsum_le_tsum_norm (A.summable ha x).norm).trans
    (Summable.tsum_le_tsum (A.weighted ha x) (A.summable ha x).norm A.finite)

def Entry.collect (F : I → Entry Ω α) (hF : Summable (fun i => (F i).total)) :
    Entry Ω α where
  Path := Σ i, (F i).Path
  value x p := (F p.1).value x p.2
  length p := (F p.1).length p.2
  bound p := (F p.1).bound p.2
  len p := (F p.1).len p.2
  nn p := (F p.1).nn p.2
  controls x p := (F p.1).controls x p.2
  finite := by
    change Summable (fun p : Σ i, (F i).Path => (F p.1).weight p.2)
    rw [summable_sigma_of_nonneg (f := fun p : Σ i, (F i).Path => (F p.1).weight p.2)
      (fun p => (F p.1).weight_nn p.2)]
    exact ⟨fun i => (F i).finite, hF⟩

theorem Entry.collect_total (F : I → Entry Ω α) (hF : Summable (fun i => (F i).total)) :
    (Entry.collect F hF).total = ∑' i, (F i).total :=
  (Entry.collect F hF).finite.tsum_sigma

theorem Entry.collect_read (F : I → Entry Ω α) (hF : Summable (fun i => (F i).total))
    (ha : 0 ≤ α) (x : Ω) :
    (Entry.collect F hF).read x = ∑' i, (F i).read x :=
  ((Entry.collect F hF).summable ha x).tsum_sigma

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.Entry
#print axioms XuGap.GroupedPaths.Entry.weight
#print axioms XuGap.GroupedPaths.Entry.total
#print axioms XuGap.GroupedPaths.Entry.read
#print axioms XuGap.GroupedPaths.Entry.weight_nn
#print axioms XuGap.GroupedPaths.Entry.total_nn
#print axioms XuGap.GroupedPaths.Entry.weighted
#print axioms XuGap.GroupedPaths.Entry.summable
#print axioms XuGap.GroupedPaths.Entry.read_le
#print axioms XuGap.GroupedPaths.Entry.collect
#print axioms XuGap.GroupedPaths.Entry.collect_total
#print axioms XuGap.GroupedPaths.Entry.collect_read
