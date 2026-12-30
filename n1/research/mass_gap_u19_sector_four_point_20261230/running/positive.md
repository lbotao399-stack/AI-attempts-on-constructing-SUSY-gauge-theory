# The same sector assertions at strictly positive mass

This is a separate integration check with
[the positive mass theorem in #2045](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4c523d728f443c6dbb6e438d39e7cafeb949d722/n1/research/mass_gap_d01_ordered_mass_comparison_20261230/positive/README.md).
It uses the [unchanged target](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d1253f15e1c9806f4c9092b5649d124b4c277787/n1/research/lattice_gap_statement_20261229/LatticeGap/Nonfree.lean)
and has three parts.

1. Requiring strict positivity leaves `FinalNonfree` equivalent
   to itself with this extra requirement. From any witness,
   `same_vacua` adds a sufficiently small positive mass depending
   on the cutoff. The original mass can depend on the period.
   The new witness keeps the *very same* `Vacua`.
2. Starting with a **massless** witness, the positive mass can
   be taken common to every period and smaller than each
   prescribed positive cap. The converse uses the included
   `EveryLabel` comparison with its own massless reference.
   The comparison covers both insertion orders, including
   the labels outside any one fixed finite list.
3. Even before taking a terminal witness, reindexing selections
   by the `Uniform` comparison preserves all three predicates on
   the mixtures. It leaves each selected mixture unchanged, so
   it also preserves the quantifier over **every** decomposition.
   No choice of a common exceptional set over all decompositions
   occurs.

These implications do not give a massless witness or a rate
for the size of the admissible masses. They do not verify the
mass prescribed by [#1628](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1628).

## Reproduction

Build the [pinned version of #2045](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4c523d728f443c6dbb6e438d39e7cafeb949d722/n1/research/mass_gap_d01_ordered_mass_comparison_20261230/replay.md).
Use its verified output directory as the argument to

```sh
python3 -I -B -W error running/check_positive.py /path/to/that/output
```

[The check](check_positive.py) reads the following block, loads
the existing objects and compiles the two additional lattice
statement modules and the block in a temporary directory with
`--trust=0`. All three reports use only the standard three
axioms. This is an optional Lean compilation test outside the
[main kernel replay](../replay.md).

```lean
import PositiveMass.Massless
import LatticeGap.Nonfree

noncomputable section
namespace SectorTransfer

open Filter Topology MeasureTheory GoT LatticeGap
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact LatticeDag.Ordered
open PositiveMass

def StrictNonfree : Prop :=
  ∃ (tr : Trajectory) (R : Renormalization tr) (v : Vacua),
    Strict tr ∧ IsLatticeLimit R v ∧ ∀ᵐ l ∂v.μ, Good (v.T l) ∧ Nonfree (v.T l)

theorem strict_nonfree : FinalNonfree ↔ StrictNonfree := by
  constructor
  · rintro ⟨_,R,v,h,hg⟩
    obtain ⟨s,S,hp,_,_,_,hv⟩ := same_vacua h (cap := fun _ => 1) (fun _ => zero_lt_one)
    exact ⟨s,S,v,hp,hv,hg⟩
  · rintro ⟨tr,R,v,_,h,hg⟩
    exact ⟨tr,R,v,h,hg⟩

def ZeroNonfree : Prop :=
  ∃ (tr : Trajectory) (R : Renormalization tr) (v : Vacua),
    tr.Massless ∧ IsLatticeLimit R v ∧ ∀ᵐ l ∂v.μ, Good (v.T l) ∧ Nonfree (v.T l)

def CommonNonfree (cap : ℕ → ℝ) : Prop :=
  ∃ (s : Trajectory) (D X : Notes s) (v : Vacua), common s cap ∧ EveryLabel D X ∧
    IsLatticeLimit (carry D) v ∧ ∀ᵐ l ∂v.μ, Good (v.T l) ∧ Nonfree (v.T l)

theorem common_nonfree {cap : ℕ → ℝ} (hc : ∀ N, 0 < cap N) :
    ZeroNonfree ↔ CommonNonfree cap := by
  constructor
  · rintro ⟨tr,R,v,h₀,hv,hg⟩
    obtain ⟨s,D,X,he,hm,hr,_,hu⟩ := PositiveMass.both tr (atZero R) (atZero R) hc
    have hi : IsLatticeLimit D.R v := identical (he.trans (erase_zero h₀)) hr hv
    exact ⟨s,D,X,v,hm,hu,hu.same.lattice hi,hg⟩
  · rintro ⟨s,D,X,v,_,hu,hv,hg⟩
    exact ⟨massless s,D.R,v,fun _ _ => rfl,hu.same.swap.lattice hv,hg⟩

theorem sector_equivalence {tr tr' : Trajectory} {R : Renormalization tr} {S : Renormalization tr'}
    (u : Uniform (Xi.corrA R) (Xi.corrA S)) (L : Selection S → Mixture) :
    ((rebuild u L).RunningSectors ↔ (keep S L).RunningSectors) ∧
    ((rebuild u L).CumulantSectors ↔ (keep S L).CumulantSectors) ∧
    ((rebuild u L).NonfreeSectors ↔ (keep S L).NonfreeSectors) := by
  let e := selections u.corr
  refine ⟨?_,?_,?_⟩
  all_goals exact ⟨fun h s => h (e.symm s),fun h s => h (e s)⟩

#print axioms SectorTransfer.strict_nonfree
#print axioms SectorTransfer.common_nonfree
#print axioms SectorTransfer.sector_equivalence

end SectorTransfer
end
```
