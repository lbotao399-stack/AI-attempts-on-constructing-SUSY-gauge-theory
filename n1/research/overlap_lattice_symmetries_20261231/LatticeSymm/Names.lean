import LatticeSymm.Currents
import LatticeSymm.Odd

/-! A concrete supplier for the current condition and the original list.
The other names and the charge action can be kept as parameters. -/

noncomputable section

open scoped BigOperators
open LatticeGap XuGap.ActualFiniteSU2OverlapU01 LatticeDag LatticeDag.Symmetry
open LatticeDag.OneMap Recon.Quarter

open GoT GoT.Theory LatticeDag.FieldNodes
open scoped Matrix

namespace LatticeSymm

open LatticeDag.Construct LatticeDag.NameList

/-- A single pair of complex coefficients for all vector and undotted spin indices. -/
def current (s t : ℂ) (μ : Fin 4) (i : Fin 2) : Label :=
  s • currentS (μ - 1) (upper i) + t • currentT (μ - 1) (upper i)

theorem current_dim (s t : ℂ) (μ : Fin 4) (i : Fin 2) : current s t μ i ∈ Label.dim 7 :=
  add_mem (Submodule.smul_mem _ _ (currentS_dim _ _)) (Submodule.smul_mem _ _ (currentT_dim _ _))

theorem current_law {n : Names} {s t : ℂ} (hJ : n.J = current s t) : QuarterCurrent n := by
  apply (component_law n).mpr
  intro ρ σ h κ l ν i
  simp only [hJ, current, add_sub_cancel_right, map_add, map_smul, S_transforms h ν (upper i), T_transforms h ν (upper i),
    act_upper h l, Finset.smul_sum, smul_add, Finset.sum_add_distrib]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ => ?_ <;> simp only [smul_smul] <;> congr 1 <;> ring

theorem list_of_current {n : Names} {s t : ℂ} (hJ : n.J = current s t)
    (name : LatticeDag.Xi.PlusName n) (dims : Action.NameDims n) (mirror : MirrorList n) :
    ListConditions n :=
  ⟨name, odd_names (current_law hJ) mirror.toMirrorNames, dims, mirror⟩

/-- The original mirror construction keeps this current and all its signs.
The axial vector and the stress are symmetrized as in the upstream list. -/
def names (s t : ℂ) (n : Names) : Names := mirrored {n with J := current s t}

theorem named_list (s t : ℂ) (n : Names) (name : LatticeDag.Xi.PlusName n) (hφ : n.φ ∈ Label.dim 6)
    (hR : ∀ μ, n.R μ ∈ Label.dim 6) (hδ : ∀ α k, ∀ V ∈ Label.dim k, n.δ α V ∈ Label.dim (k + 1)) :
    ListConditions (names s t n) ∧ QuarterCurrent (names s t n) := by
  have q : QuarterCurrent {n with J := current s t} := current_law rfl
  exact ⟨listConditions_mirrored (n := {n with J := current s t}) name (odd_current q) ⟨hφ, hR, hδ⟩,
    current_law (s := s) (t := t) rfl⟩

end LatticeSymm

#print axioms LatticeSymm.current_dim
#print axioms LatticeSymm.current_law
#print axioms LatticeSymm.list_of_current
#print axioms LatticeSymm.named_list
