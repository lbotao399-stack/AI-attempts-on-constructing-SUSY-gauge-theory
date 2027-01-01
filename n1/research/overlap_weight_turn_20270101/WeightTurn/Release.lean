import WeightTurn.Extract

/-! Ordered release of the fitted rows. The outer onset may depend on the weight, and the inner onset on both weight and period. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter Recon.Quarter
namespace WeightTurn

open LatticeDag.OneMap OrderedIndex

abbrev Columns := ℕ → Label →ₗ[ℂ] Fam
abbrev Region := ℕ → ℕ → ℕ → Prop

variable {tr : Trajectory} {R : Renormalization tr} {J : Columns} {s : Region}
  {A : Submodule ℂ Fam} {G : Set Label}

def Release (s : Region) : Prop :=
  ∀ d, ∀ᶠ i in atTop, ∀ᶠ N in atTop, s d i N

def realizes (R : Renormalization tr) (s : Region) (J : Columns) : Prop :=
  ∀ d V, PureWeight d V → ∀ i N, s d i N → fam R V i N = J d V i N

def tests (J : Columns) (A : Submodule ℂ Fam) : Prop :=
  ∀ d V, PureWeight d V → familyQuarter (J d V) - J d (lQuarter V) ∈ A

theorem delayed (i₀ : ℕ → ℕ) (N₀ : ℕ → ℕ → ℕ) :
    Release (fun d i N => i₀ d ≤ i ∧ N₀ d i ≤ N) := by
  intro d
  filter_upwards [eventually_ge_atTop (i₀ d)] with i hi
  filter_upwards [eventually_ge_atTop (N₀ d i)] with N hn
  exact ⟨hi,hn⟩

theorem realized_difference (b : Release s) (h : realizes R s J) {d : ℕ} {V : Label}
    (v : PureWeight d V) :
    discrepancy R V - (familyQuarter (J d V) - J d (lQuarter V)) ∈ NullTwist.eventualZero := by
  filter_upwards [b d] with i t
  filter_upwards [t] with N p
  change (familyQuarter (fam R V) i N - fam R (lQuarter V) i N) -
    (familyQuarter (J d V) i N - J d (lQuarter V) i N) = 0
  rw [h d _ v.phase i N p,sub_eq_zero]
  congr 1
  ext1 γ
  rw [family_at,family_at,h d _ v i N p]

theorem release_iff (b : Release s) (h : realizes R s J) (a : NullTwist.eventualZero ≤ A) :
    NullTwist.equivariant R A ↔ tests J A := by
  rw [by_weight]
  refine ⟨fun x d V v => ?_,fun y d V v => ?_⟩
  · have z := A.sub_mem (x d V v) (a (realized_difference b h v))
    rwa [sub_sub_cancel] at z
  · have z := A.add_mem (a (realized_difference b h v)) (y d V v)
    rwa [sub_add_cancel] at z

theorem zero_tail : NullTwist.eventualZero ≤ NullTwist.tails tr := by
  intro F f
  filter_upwards [f] with i hi
  filter_upwards [hi] with N hn
  intro γ U x
  simp [hn]

theorem exterior_iff (b : Release s) (h : realizes R s J) (g : Submodule.span ℂ G = ⊤) :
    NullTwist.exteriorTest R G ↔ tests J (NullTwist.tails tr) :=
  (NullTwist.span_iff g).trans (release_iff b h zero_tail)

end WeightTurn

#print axioms WeightTurn.delayed
#print axioms WeightTurn.realized_difference
#print axioms WeightTurn.release_iff
#print axioms WeightTurn.zero_tail
#print axioms WeightTurn.exterior_iff
