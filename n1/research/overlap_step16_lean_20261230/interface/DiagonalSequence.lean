import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Linarith

/-! Conditional diagonal selection for Limits §4 (9). The outer index
already enumerates the chosen periods and the inner index the chosen cutoff
depths. No density/equicontinuity of actual physical tests is assumed proved. -/
open Filter
open scoped Topology
noncomputable section
namespace Step16Diagonal

/-- Choose strictly increasing cutoffs from arbitrary row thresholds. -/
def increasingMajorant (q : ℕ → ℕ) : ℕ → ℕ
  | 0 => q 0
  | m+1 => max (q (m+1)) (increasingMajorant q m + 1)

theorem majorant_ge (q : ℕ → ℕ) (m : ℕ) : q m ≤ increasingMajorant q m := by
  cases m with
  | zero => exact le_rfl
  | succ m => exact le_max_left _ _

theorem majorant_strict (q : ℕ → ℕ) : StrictMono (increasingMajorant q) := by
  apply strictMono_nat_of_lt_succ
  intro m
  exact (Nat.lt_succ_self _).trans_le (le_max_right _ _)

/-- Simultaneous countable test selection for an iterated limit. At each
outer index m, satisfy the first m+1 tests to accuracy 1/(m+1), any
arbitrary depth lower bound B(m), and any eventual row property Good.
The finite test indexing is shared by all lists; no separate chosen
sequence for the individual observable is used. -/
theorem diagonalCountable {X : Type*} [PseudoMetricSpace X]
    (F : ℕ → ℕ → ℕ → X) (G : ℕ → ℕ → X) (L : ℕ → X)
    (hinner : ∀ m j, Tendsto (fun n => F m n j) atTop (𝓝 (G m j)))
    (houter : ∀ j, Tendsto (fun m => G m j) atTop (𝓝 (L j)))
    (B : ℕ → ℕ) (Good : ℕ → ℕ → Prop)
    (hGood : ∀ m, ∀ᶠ n in atTop, Good m n) :
    ∃ cut : ℕ → ℕ, StrictMono cut ∧ (∀ m, B m ≤ cut m ∧ Good m (cut m)) ∧
      (∀ m j, j ≤ m → dist (F m (cut m) j) (G m j) < 1 / ((m : ℝ)+1)) ∧
      (∀ j, Tendsto (fun m => F m (cut m) j) atTop (𝓝 (L j))) := by
  classical
  have rows : ∀ m, ∃ q : ℕ, ∀ n ≥ q, B m ≤ n ∧ Good m n ∧
      ∀ j ∈ Finset.range (m+1), dist (F m n j) (G m j) < 1 / ((m : ℝ)+1) := by
    intro m
    have tests : ∀ᶠ n in atTop, ∀ j ∈ Finset.range (m+1),
        dist (F m n j) (G m j) < 1 / ((m : ℝ)+1) := by
      apply (eventually_all_finset _).2
      intro j _
      exact (Metric.tendsto_nhds.1 (hinner m j)) _ (by positivity)
    exact eventually_atTop.1 ((eventually_ge_atTop (B m)).and ((hGood m).and tests))
  choose q hq using rows
  let cut := increasingMajorant q
  have props (m : ℕ) := hq m (cut m) (majorant_ge q m)
  have ht (m j : ℕ) (hj : j ≤ m) :
      dist (F m (cut m) j) (G m j) < 1 / ((m : ℝ)+1) :=
    (props m).2.2 j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  refine ⟨cut, majorant_strict q, fun m => ⟨(props m).1,(props m).2.1⟩, ht, ?_⟩
  intro j
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hrate : ∀ᶠ m : ℕ in atTop, 1 / ((m : ℝ)+1) < ε/2 :=
    (tendsto_order.1 (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))).2 _ (by linarith)
  filter_upwards [eventually_ge_atTop j, hrate,
      (Metric.tendsto_nhds.1 (houter j)) (ε/2) (by linarith)] with m hm he hgo
  have hh := ht m j hm
  exact (dist_triangle _ _ _).trans_lt (by linarith)

/-- Extension from the countable selection to every test. `Compatible`
can require the same field list and common support/box; `δ` can be a
specified finite derivative seminorm of the difference. A density
statement only matters together with bounds on the difference for BOTH
the diagonal sequence and L, with a constant uniform over approximants.
The onset of the sequential bound may depend on the chosen pair. -/
theorem extendCountable {T X : Type*} [PseudoMetricSpace X]
    (A : ℕ → T → X) (L : T → X) (e : ℕ → T)
    (C : T → ℝ) (δ : T → ℕ → ℝ) (Compatible : T → ℕ → Prop)
    (hC : ∀ x, 0 < C x)
    (hdense : ∀ x ε, 0 < ε → ∃ j, Compatible x j ∧ δ x j < ε)
    (hA : ∀ x j, Compatible x j → ∀ᶠ n in atTop,
      dist (A n x) (A n (e j)) ≤ C x * δ x j)
    (hL : ∀ x j, Compatible x j → dist (L (e j)) (L x) ≤ C x * δ x j)
    (hcount : ∀ j, Tendsto (fun n => A n (e j)) atTop (𝓝 (L (e j)))) :
    ∀ x, Tendsto (fun n => A n x) atTop (𝓝 (L x)) := by
  intro x
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨j, hc, hd⟩ := hdense x (ε / 3 / C x) (div_pos (div_pos hε (by norm_num)) (hC x))
  have hj : C x * δ x j < ε/3 := by
    rw [mul_comm]
    exact (lt_div_iff₀ (hC x)).mp hd
  have hL' := hL x j hc
  filter_upwards [hA x j hc, (Metric.tendsto_nhds.1 (hcount j)) (ε/3) (by linarith)] with n hn he
  have htri := dist_triangle (A n x) (A n (e j)) (L x)
  have htri' := dist_triangle (A n (e j)) (L (e j)) (L x)
  linarith

/-- A shared diagonal for every test from countably many box/list classes.
`P m n u` can assert an entire local bound for class u at regulator
(m,n); each such class property must actually hold eventually in the
inner limit. The diagonal enforces the first m+1 of them, alongside
arbitrary regulator constraints, before using same-class density.
This is not a derivation of such eventual uniform bounds from a mere
pointwise iterated limit. -/
theorem diagonalAllTests {T X : Type*} [PseudoMetricSpace X]
    (F : ℕ → ℕ → T → X) (G : ℕ → T → X) (L : T → X) (e : ℕ → T)
    (hinner : ∀ m j, Tendsto (fun n => F m n (e j)) atTop (𝓝 (G m (e j))))
    (houter : ∀ j, Tendsto (fun m => G m (e j)) atTop (𝓝 (L (e j))))
    (B : ℕ → ℕ) (Good : ℕ → ℕ → Prop)
    (hGood : ∀ m, ∀ᶠ n in atTop, Good m n)
    (P : ℕ → ℕ → ℕ → Prop) (hP : ∀ m u, ∀ᶠ n in atTop, P m n u)
    (boxClass : T → ℕ) (C : T → ℝ) (δ : T → ℕ → ℝ)
    (Compatible : T → ℕ → Prop) (hC : ∀ x, 0 < C x)
    (hdense : ∀ x ε, 0 < ε → ∃ j, Compatible x j ∧ δ x j < ε)
    (hA : ∀ x j m n, Compatible x j → P m n (boxClass x) →
      dist (F m n x) (F m n (e j)) ≤ C x * δ x j)
    (hL : ∀ x j, Compatible x j → dist (L (e j)) (L x) ≤ C x * δ x j) :
    ∃ cut : ℕ → ℕ, StrictMono cut ∧ (∀ m, B m ≤ cut m ∧ Good m (cut m)) ∧
      (∀ m u, u ≤ m → P m (cut m) u) ∧
      (∀ x, Tendsto (fun m => F m (cut m) x) atTop (𝓝 (L x))) := by
  let good' (m n : ℕ) := Good m n ∧ ∀ u ∈ Finset.range (m+1), P m n u
  have hgood' (m : ℕ) : ∀ᶠ n in atTop, good' m n :=
    (hGood m).and ((eventually_all_finset _).2 (fun u _ => hP m u))
  obtain ⟨cut, hc, hg, _, ht⟩ := diagonalCountable
    (fun m n j => F m n (e j)) (fun m j => G m (e j)) (fun j => L (e j))
    hinner houter B good' hgood'
  have hp (m u : ℕ) (hu : u ≤ m) : P m (cut m) u :=
    (hg m).2.2 u (Finset.mem_range.mpr (Nat.lt_succ_of_le hu))
  refine ⟨cut, hc, (fun m => ⟨(hg m).1,(hg m).2.1⟩), hp, ?_⟩
  apply extendCountable (fun m x => F m (cut m) x) L e C δ Compatible hC hdense _ hL ht
  intro x j hj
  filter_upwards [eventually_ge_atTop (boxClass x)] with m hm
  exact hA x j m (cut m) hj (hp m (boxClass x) hm)

#print axioms majorant_strict
#print axioms diagonalCountable
#print axioms extendCountable
#print axioms diagonalAllTests
end Step16Diagonal
