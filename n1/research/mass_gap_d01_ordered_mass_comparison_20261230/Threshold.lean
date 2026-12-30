import OrderedMass.Period

/-! Finite sets at a period and a single cutoff after which every required test is met. -/
noncomputable section
namespace OrderedMass
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open LatticeGap Filter Topology
variable {tr : Trajectory} {i j n : ℕ} {ε σ : ℝ} {γ : List (Fin 4)} {l : List Factor}
variable {F : Correction} {V W : Label}

theorem generators (n : ℕ) :
    ∃ S : Finset Label, Submodule.span ℂ (S : Set Label) = Label.dim n :=
  Module.Finite.iff_fg.mp (labelDim_finite n)

def basisSet (n : ℕ) : Finset Label := Classical.choose (generators n)

theorem basis_span (n : ℕ) :
    Submodule.span ℂ (basisSet n : Set Label) = Label.dim n :=
  Classical.choose_spec (generators n)

theorem basis_mem {V : Label} (h : V ∈ basisSet n) : V ∈ Label.dim n := by
  rw [← basis_span n]
  exact Submodule.subset_span h

def active (tr : Trajectory) (F : Correction) (i N : ℕ) : Prop :=
  tr.a N ≤ 1 ∧ allowed F i N ∧
  ∀ n ∈ Set.Iic i, ∀ V ∈ basisSet n, ∀ γ ∈ {g : List (Fin 4) | g.length ≤ i},
    ∀ l ∈ {l : List Factor | wordWeight l ≤ i},
      size F i N V γ l ≤ cost tr n γ l (tolerance i) N

theorem eventually_active (h : LocalBounds tr F) (i : ℕ) :
    ∀ᶠ N in atTop, active tr F i N := by
  refine Filter.Eventually.and ?_ (Filter.Eventually.and (h.dimension i) ?_)
  · exact tr.a_lim.eventually (ge_mem_nhds zero_lt_one)
  · apply (Set.finite_Iic i).eventually_all.2
    intro n _
    apply (basisSet n).eventually_all.2
    intro V hv
    apply (List.finite_length_le (Fin 4) i).eventually_all.2
    intro γ _
    apply (words_finite i).eventually_all.2
    intro l _
    exact h.unit i (basis_mem hv) γ l (tolerance_pos i)

def cutoff (h : LocalBounds tr F) (i : ℕ) : ℕ :=
  Classical.choose (eventually_atTop.mp (eventually_active h i))

theorem beyond (h : LocalBounds tr F) (i N : ℕ) (hN : cutoff h i ≤ N) :
    active tr F i N :=
  Classical.choose_spec (eventually_atTop.mp (eventually_active h i)) N hN

#print axioms OrderedMass.generators
#print axioms OrderedMass.basisSet
#print axioms OrderedMass.basis_span
#print axioms OrderedMass.basis_mem
#print axioms OrderedMass.active
#print axioms OrderedMass.eventually_active
#print axioms OrderedMass.cutoff
#print axioms OrderedMass.beyond

end OrderedMass
end
