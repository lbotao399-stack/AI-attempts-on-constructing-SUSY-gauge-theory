import WeightTurn.Switch

/-! The switch is made independently on each homogeneous summand. Literal action on active rows propagates to the entire map, including every initial lattice. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter Recon.Quarter
namespace WeightTurn

open LatticeDag.OneMap OrderedIndex
variable {tr : Trajectory} {J : Columns} {s : Region} {B : Label →ₗ[ℂ] Raw}
  {R : Renormalization tr}

def turnActive (s : Region) (J : Columns) : Prop :=
  ∀ d V, PureWeight d V → ∀ i N, s d i N → ∀ γ,
    rawQuarter (J d V i N γ) = J d (lQuarter V) i N γ

open scoped Classical in
theorem built_at (e : fam R = combine (switched s J B))
    {d : ℕ} {V : Label} (h : PureWeight d V) (i N : ℕ) :
    fam R V i N = if s d i N then J d V i N else insertion B V := by
  rw [e,combine_pure _ h,switched_at]

theorem realized (e : fam R = combine (switched s J B)) : realizes R s J := by
  intro d V v i N p
  rw [built_at e v,if_pos p]

theorem aligned_pure :
    Aligned R ↔ ∀ d V, PureWeight d V → ∀ i N γ,
      rawQuarter (fam R V i N γ) = fam R (lQuarter V) i N γ := by
  refine ⟨fun h _ V _ i N γ => h i N V γ,fun h i N V γ => ?_⟩
  have q : NullTwist.equivariant R ⊥ := by
    apply by_weight.mpr
    intro d W p
    rw [Submodule.mem_bot]
    change familyQuarter (fam R W) - fam R (lQuarter W) = 0
    rw [sub_eq_zero]
    funext a b
    ext1 δ
    exact h d W p a b δ
  have z := q V
  rw [Submodule.mem_bot,sub_eq_zero] at z
  exact congrArg (fun F : Fam => F i N γ) z

theorem glued_turn (b : Lift B) (e : fam R = combine (switched s J B)) :
    Aligned R ↔ turnActive s J := by
  rw [aligned_pure]
  constructor
  · intro a d V v i N p γ
    rw [← realized e d V v i N p,← realized e d _ v.phase i N p]
    exact a d V v i N γ
  intro a d V v i N γ
  rw [built_at e v,built_at e v.phase]
  split
  · next p => exact a d V v i N p γ
  · exact bare_aligned tr b i N V γ

theorem active_tail (b : Release s) (t : turnActive s J) :
    tests J NullTwist.eventualZero := by
  intro d V v
  filter_upwards [b d] with i hi
  filter_upwards [hi] with N hn
  rw [Pi.sub_apply,Pi.sub_apply,sub_eq_zero]
  ext1 γ
  exact t d V v i N hn γ

end WeightTurn

#print axioms WeightTurn.built_at
#print axioms WeightTurn.realized
#print axioms WeightTurn.aligned_pure
#print axioms WeightTurn.glued_turn
#print axioms WeightTurn.active_tail
