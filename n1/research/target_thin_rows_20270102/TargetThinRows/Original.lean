import TargetThinRows.Power
import TargetThinRows.Amplification

/-! Supply the two one-step estimates separately, with the physical weight exponents of Columns. The contraction of the product is then a theorem. -/

namespace TargetThinRows
noncomputable section
open Filter Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : ℕ → Type} [∀ s, NormedAddCommGroup (A s)] [∀ s, NormedSpace ℂ (A s)]

namespace Chain
variable (t : Chain E A)

structure Columns where
  w : ℝ
  admissible : 3 ≤ w
  C : ℕ → ℝ
  L : ℕ → ℝ
  y : ℕ → ℝ
  d : ℕ → ℝ
  one : ∀ i, 1 ≤ C i
  big : ∀ i, 1 ≤ L i
  mesh : ∀ i, y (i+1) = y i * L i
  first : 1 ≤ y 0
  dpos : ∀ i, 0 ≤ d i
  block : ∀ i, (4*C i)^30 ≤ L i
  stencil : ∀ i v, ‖t.column i v‖ ≤ d i * ‖v‖
  lift : ∀ i v, ‖t.up i v‖ ≤ C i * L i ^ (w-4) * ‖v‖
  gain : ∀ i v, t.read (i+1) v = 0 →
    t.price i (t.step i v) ≤ C i * L i ^ (-(w-3)) * ‖v‖

namespace Columns
variable {t : Chain E A} (g : t.Columns)

theorem mesh_ge (n : ℕ) : 1 ≤ g.y n := by
  induction n with
  | zero => exact g.first
  | succ n ih => rw [g.mesh]; exact one_le_mul_of_one_le_of_one_le ih (g.big _)

theorem product (i : ℕ) : (g.C i * g.L i ^ (g.w-4)) *
    (g.C i * g.L i ^ (-(g.w-3))) ≤ g.C i ^ 2 / g.L i := by
  have c := zero_lt_one.trans_le (g.one i)
  have l := zero_lt_one.trans_le (g.big i)
  exact cancel_weight (w := g.w) (by positivity) c.le l le_rfl le_rfl

def rates : t.Rates where
  a i := g.C i * g.L i ^ (g.w - 4)
  b i := g.C i * g.L i ^ (-(g.w - 3))
  d := g.d
  apos i := mul_nonneg (zero_le_one.trans (g.one _))
    (Real.rpow_nonneg (zero_le_one.trans (g.big _)) _)
  bpos i := mul_nonneg (zero_le_one.trans (g.one _))
    (Real.rpow_nonneg (zero_le_one.trans (g.big _)) _)
  dpos := g.dpos
  lift := g.lift
  stencil := g.stencil
  drop := g.gain
  gap i := by
    have c := zero_lt_one.trans_le (g.one i)
    have l := zero_lt_one.trans_le (g.big i)
    exact step_gap (by positivity) (by positivity) (g.one i) (g.big i) (g.block i) (g.product i)

def schedule : g.rates.Schedule where
  y := g.y
  C := g.C
  L := g.L
  y_pos i := zero_lt_one.trans_le (g.mesh_ge i)
  mesh := g.mesh
  big := g.big
  one := g.one
  cost := g.block
  link := g.product

theorem growth (n : ℕ) :
    ‖(t.ascend n).toContinuousLinearMap‖ ≤ g.y n ^ (g.w - 3) :=
  g.schedule.columns g.admissible g.first (fun _ => le_rfl) n

end Columns

end Chain

end
end TargetThinRows

#print axioms TargetThinRows.Chain.Columns
#print axioms TargetThinRows.Chain.Columns.mesh_ge
#print axioms TargetThinRows.Chain.Columns.product
#print axioms TargetThinRows.Chain.Columns.rates
#print axioms TargetThinRows.Chain.Columns.schedule
#print axioms TargetThinRows.Chain.Columns.growth
