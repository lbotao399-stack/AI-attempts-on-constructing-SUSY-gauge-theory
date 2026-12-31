import InteriorJets.Price

/-! A contracted derivative is measurable on the original chart and supported on each representative event at the evaluation point. -/
namespace XuGap.InteriorJets
noncomputable section
open scoped BigOperators

open Guarded
open scoped ContDiff
variable {ι χ J T Seed E : Type} [Fintype ι] [Fintype χ] (coord : J × χ ↪ ι)
    [NormedAddCommGroup E] [NormedSpace ℝ E] {K n : ℕ}
    (blocked : Seed → Finset T) (g : Fin n → Record T J)
    {R d : ℝ} (pr : 0 < R) (lo : 1 < d) (hi : d < 2)
    {chart : Set (ι → ℝ)} (Z : chart → E → ι → ℝ) (x : E)
    (dz : ∀ z, ContDiff ℝ K (Z z)) (mz : ∀ y, Measurable (fun z => Z z y))
    (center : ∀ z, Z z x = z.val)
    {Y : Type} [Fintype Y] (f : Y → chart → E → ℂ)
    (df : ∀ y z, ContDiff ℝ K (f y z)) (mf : ∀ y u, Measurable (fun z => f y z u))
    {m : ℕ} (hm : m ≤ K) (v : Fin m → E) (hv : ∀ i, ‖v i‖ ≤ 1)

omit [Fintype Y] [NormedAddCommGroup E] [NormedSpace ℝ E] in
include mz mf in
theorem split_measured (p : picks g) (y : Y) (u : E) (R d : ℝ) :
    Measurable (fun z => split coord blocked g R d (Z z) (f y z) p u) := by
  have e (r s : ℝ) (j : J) : Measurable (fun z => radial coord r s j (Z z u)) :=
    (radial_smooth (A := r) (B := s) coord j).continuous.measurable.comp (mz u)
  exact part_measurable blocked g _ _ (e (2*R) (8*R)) (e R (d*R)) _ (mf y u) p

def entry (R d : ℝ) (p : picks g) (y : Y) (z : chart) :=
  iteratedFDeriv ℝ m (split coord blocked g R d (Z z) (f y z) p) x v

omit [Fintype Y] in
include dz mz df mf hm in
theorem entry_measured (R d : ℝ) (p : picks g) (y : Y) :
    Measurable (entry coord blocked g Z x f v R d p y) :=
  measured (fun z => split coord blocked g R d (Z z) (f y z) p)
    (fun z => split_smooth coord blocked g _ (dz z) _ (df y z) p)
    (fun u => split_measured coord blocked g Z mz f mf p y u R d) m hm x v

omit [Fintype Y] in
include dz center pr lo in
theorem entry_support [DecidableEq J] (p : picks g) (y : Y) (z : chart)
    (nz : entry coord blocked g Z x f v R d p y z ≠ 0) :
    ∀ j ∈ edges g p, large coord R z.val j := by
  rw [← center z]
  exact only_large coord blocked g pr lo (Z z) x (dz z) (f y z) p v nz

end
end XuGap.InteriorJets
#print axioms XuGap.InteriorJets.split_measured
#print axioms XuGap.InteriorJets.entry
#print axioms XuGap.InteriorJets.entry_measured
#print axioms XuGap.InteriorJets.entry_support
