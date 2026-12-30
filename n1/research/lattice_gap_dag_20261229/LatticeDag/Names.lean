import LatticeDag.FieldNodes

/-!
# What has to be chosen before the limit

The leaves about one programme hold only if some of its data are chosen well. No hypothesis about the reconstruction shows this. The two choices are:

**The names of the charges.** `Chosen` says that `P.limit s` is the reconstructed theory. It says nothing about `φ, φ̄, R, J, J̄, Θ` and the variations
`δ, δ̄`: all of them could be 0 (`Checks/Joint.lean`, `blank_choice`), and then `Charges.ChargeScale` is false. `Names` is a list of lattice fields for
them, the same for all selections, and `Named` says that `P.limit` has these names. Which lattice fields they are is written in the notes: the
renormalized gluino bilinears, the chiral current, the supercurrents and the stress tensor of OA `overlap_supercharge_algebra_dec25.md` and OA
`overlap_schedule_symmetry_dec26.md` §1; in Lean only the field of `φ` is written down (`Xi.PhiIsPlus`). The numbers `a, r, r̄` and the operators
`Q, Q̄` are fixed by the leaves about the charges.

**The renormalization `P.R`.** One linear map from labels to lattice fields serves all leaves. It has to satisfy at the same time:
1. for each dimension the fields of the labels up to it are **all** fields up to it, modulo fields that are 0 in the limit
   (`Derivatives`, `FreeLimit`, `FieldEquations`). One map does this for all dimensions if the dimensions of the graded pieces agree
   (`Checks/Joint.lean`, `one_map`), and `FieldEquations` with `NullFields` says that they do;
2. it commutes with fermion parity and with the four lattice reflections, exactly, because `BoundsSplit.ReflectionPositive` is at a fixed period;
3. in dimension 3 the label of `φ` goes to a multiple of the microscopic plus field (`Xi.PlusRenormalized`, `Xi.PhiIsPlus`).
No note writes such a map. The notes have one prescription for each highest dimension, with these properties modulo fields that are 0 in the limit
(`OneMap.Prescriptions`; they are not defined in Lean yet). **From them one map with 2 and 3 is proved to exist** (`OneMap.exists_one`): the mean over the
finite group of the reflections and parity makes a prescription exactly covariant, and invariant complements of the spaces of labels glue the
prescriptions. The map changes only by fields that are 0 in the limit, so the limits are the same (`OneMap.limitIs_of_null`). For 1 the leaves are
kept. The trajectory has to be thinned first until all correlation functions converge; then all selections have the same limit (`Checks/Joint.lean`, `selection_agree`).
OA is `n1/research/overlap_adjoint_20261205`.
-/

noncomputable section

open GoT GoT.Theory LatticeGap Module

namespace LatticeDag.FieldNodes

/-- Lattice fields for the current multiplet, and the action of the charges on lattice fields. -/
structure Names where
  φ : Label
  φb : Label
  R : Fin 4 → Label
  J : Fin 4 → Fin 2 → Label
  Jb : Fin 4 → Fin 2 → Label
  Θ : Fin 4 → Fin 4 → Label
  δ : Fin 2 → Module.End ℂ Label
  δb : Fin 2 → Module.End ℂ Label

/-- The limit theory `M` has the names `n`. -/
structure HasNames (n : Names) (M : Mixture) : Prop where
  φ : M.read n.φ = M.T.φ
  φb : M.read n.φb = M.T.φb
  R : ∀ μ, M.read (n.R μ) = M.T.R μ
  J : ∀ μ α, M.read (n.J μ α) = M.T.J μ α
  Jb : ∀ μ α, M.read (n.Jb μ α) = M.T.Jb μ α
  Θ : ∀ μ ν, M.read (n.Θ μ ν) = M.T.Θ μ ν
  δ : ∀ α V, M.read (n.δ α V) = M.T.δ α (M.read V)
  δb : ∀ α V, M.read (n.δb α V) = M.T.δb α (M.read V)

/-- **Choice, not a theorem.** Every limit theory of `P` has the names `n`. -/
def Named (P : Programme) (n : Names) : Prop := ∀ s, HasNames n (P.limit s)

/-- An operation on labels that keeps the kernel of `r` acts on the image. -/
theorem descend {L : Type*} [AddCommGroup L] [Module ℂ L] {r : Label →ₗ[ℂ] L} (hr : Function.Surjective r) (d : Module.End ℂ Label)
    (hd : ∀ V, r V = 0 → r (d V) = 0) : ∃ e : Module.End ℂ L, ∀ V, r (d V) = e (r V) := by
  obtain ⟨j, hj⟩ := r.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hr)
  refine ⟨r ∘ₗ d ∘ₗ j, fun V => ?_⟩
  have h := hd (V - j (r V)) (by rw [map_sub, sub_eq_zero]; exact (LinearMap.congr_fun hj (r V)).symm)
  rw [map_sub, map_sub, sub_eq_zero] at h
  exact h

/-- **The names can be given to every reconstructed theory.** The only condition is that the variation of a field that is 0 in the limit is 0 in
the limit. So `Named` does not contradict `Chosen`. -/
theorem exists_named (P : Programme) (E : Euclid P) (n : Names) (built : ∀ s, ∃ M, Built s.S (E.G s) (E.o s) M)
    (h : ∀ s α V, V ∈ null (E.G s) → n.δ α V ∈ null (E.G s)) (hb : ∀ s α V, V ∈ null (E.G s) → n.δb α V ∈ null (E.G s)) :
    ∃ l : Selection P.R → Mixture, Chosen ⟨P.tr, P.R, l⟩ ⟨E.o, E.G⟩ ∧ Named ⟨P.tr, P.R, l⟩ n := by
  have key (s) : ∃ M, Built s.S (E.G s) (E.o s) M ∧ HasNames n M := by
    obtain ⟨M, b⟩ := built s
    have k (V) : M.read V = 0 ↔ V ∈ null (E.G s) := by rw [← b.ker, LinearMap.mem_ker]
    choose e he using fun α => descend b.onto (n.δ α) fun V hV => (k _).2 (h s α V ((k _).1 hV))
    choose e' he' using fun α => descend b.onto (n.δb α) fun V hV => (k _).2 (hb s α V ((k _).1 hV))
    refine ⟨⟨{ M.T with
      δ := e, δb := e', φ := M.read n.φ, φb := M.read n.φb, R := fun μ => M.read (n.R μ), J := fun μ α => M.read (n.J μ α)
      Jb := fun μ α => M.read (n.Jb μ α), Θ := fun μ ν => M.read (n.Θ μ ν) }, M.read, M.W⟩, ?_, ?_⟩
    · exact
        { euclidean := b.euclidean, value := b.value, continues := b.continues, onto := b.onto, dim := b.dim, ker := b.ker, star := b.star
          rot := b.rot, der := b.der
          spaces := ⟨b.spaces.dim_mono, b.spaces.dim_finite, b.spaces.dim_top, b.spaces.der_dim, b.spaces.star_dim⟩
          rotations := ⟨b.rotations.rot_dim, b.rotations.rot_poly⟩
          fields := { b.fields with }, relativity := { b.relativity with }, locality := { b.locality with } }
    · exact ⟨rfl, rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, he, he'⟩
  choose l h1 h2 using key
  exact ⟨l, fun s _ => h1 s, h2⟩

end LatticeDag.FieldNodes

#print axioms LatticeDag.FieldNodes.exists_named
