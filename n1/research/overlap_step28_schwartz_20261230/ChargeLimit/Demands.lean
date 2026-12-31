import ChargeLimit.FinitePanel
import ChargeLimit.RawConstruction
import Mathlib.Tactic.DeriveCountable

/-! A countable list of possible inequalities on one finite volume.
All scales, the profile, the Ward triple and the cutoff are fixed
outside the list. Nothing about convergence enters an inequality. -/
noncomputable section
open Paper Filter
open scoped Topology
namespace ChargeLimit.Feasibility
open Physical Ordered Reflection Reconstruction Coordinates Rotation GNS

structure Box where
  N : ℕ+
  a : ℝ
  β : ℝ
  Z : ArrayZ
  positive : 0 < a
  grading : Grading Z

def Box.table (x : Box) (c : SU2 → ℝ) : Data :=
  ⟨fun l f => latticeCorrelation (N:=x.N) x.a x.β c (expand x.Z) l f⟩

def sequence (c : SU2 → ℝ) (u : ℕ → Box) : Scheme :=
  ⟨c,fun n => (u n).N,fun n => (u n).a,fun n => (u n).β,fun n => (u n).Z⟩

structure Choice where
  c : SU2 → ℝ
  cutoff : IsCutoff c
  P : ∀ k, Patch k
  z : ℂ
  y : ℂ
  w : ℂ
  nonzero : w ≠ 0
  g : Test
  probe : Free.Probe g
  r : ℕ → ℝ
  d : ℕ → ℝ
  pos : ∀ q, 0 < r q
  scale : Tendsto r atTop (𝓝[>] 0)
  matched : Free.Matched r d

abbrev Gram := ↥(Observation.selected grams)
abbrev Chart (k n : ℕ) := ↥(Rotation.probes (Rotation.panel k n))

local instance : Countable Gram := selected_grams.1.to_subtype
local instance (k n : ℕ) : Countable (Chart k n) := (probes_countable _).to_subtype
local instance (B : TestFamily) : Countable ↥B.letters := B.countable_letters.to_subtype

inductive Demand (B : TestFamily)
  | scale (r : ℕ)
  | distribution {k : ℕ} (l : Fin k → Paper.Field) (n : ℕ) (J : Jets) (M : ℕ)
  | frequency {k : ℕ} (l : Fin k → Paper.Field) (J : Jets) (M : ℕ) (s : Codes) (a r : ℕ)
  | reflection (F : Gram) (r : ℕ)
  | rotation (k n : ℕ) (p : Chart k n) (r t : ℕ)
  | row {k : ℕ} (l : Fin k → Paper.Field) (M d : ℕ) (u : RowInput B k) (r n j t : ℕ)
  | clock (r t : ℕ)
  | ward (i : B.Insertion) (b : B.Code) (r t : ℕ)
  | pair (r q : ℕ)
  | double (j r q : ℕ)
  deriving Countable

end ChargeLimit.Feasibility
