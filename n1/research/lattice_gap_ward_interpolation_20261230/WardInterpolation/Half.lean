import WardInterpolation.Ordered

/-!
# One common undotted action and its reflected partner

The input names except for the two variations are left untouched.
The criterion concerns the ordered Ward leaf and the shift part of
NameDims only. Other conditions on the names stay separate.
-/

noncomputable section

open GoT GoT.Theory LatticeGap LatticeGap.Xi LatticeDag
open LatticeDag.FieldNodes LatticeDag.Ordered LatticeDag.Symmetry LatticeDag.NameList

namespace WardInterpolation.Native

variable {P : Programme} (R' : Renormalization P.tr) (n : Names)

/-- Replace just the variations, using the exact reflection and parity
convention of the upstream mirrored list. -/
def install (d : Fin 2 → Module.End ℂ Label) : Names :=
  { n with δ := d, δb := (mirrored { n with δ := d }).δb }

def Shift (m : Names) : Prop :=
  ∀ α k, ∀ V ∈ Label.dim k,
    m.δ α V ∈ Label.dim (k + 1) ∧ m.δb α V ∈ Label.dim (k + 1)

theorem shift_pair (d : Fin 2 → Module.End ℂ Label)
    (h : ∀ α k, ∀ V ∈ Label.dim k, d α V ∈ Label.dim (k + 1)) :
    Shift (install n d) := by
  intro α k V hV
  refine ⟨h α k V hV, ?_⟩
  change ρ (d α (ρ (lpar V))) ∈ Label.dim (k + 1)
  exact lrefl_dim _ (h α k _ (lrefl_dim _ (lpar_dim hV)))

theorem install_mirror (d : Fin 2 → Module.End ℂ Label) (m : MirrorNames n) :
    Construct.MirrorList (install n d) :=
  ⟨⟨m.φ, m.R, m.J, m.Θ⟩, fun _ _ => rfl⟩

theorem install_dims (d : Fin 2 → Module.End ℂ Label)
    (hφ : n.φ ∈ Label.dim 6) (hφb : n.φb ∈ Label.dim 6)
    (hR : ∀ μ, n.R μ ∈ Label.dim 6) (hδ : Shift (install n d)) :
    Action.NameDims (install n d) :=
  ⟨hφ, hφb, hR, hδ⟩

/-- For each generator at doubled weight k, check at most the joint rank
at k+1 plus one paired probes. All selections are in the same pool. -/
def Checks (G : ℕ → Set Label) : Prop :=
  ∀ α k, ∀ V ∈ G k, ∀ S : Finset (Probe P),
    S.card ≤ budget (observations R') (Label.dim (k + 1)) →
    TestOn (observations R') (current R' (fun μ => n.J μ α)) (Label.dim (k + 1)) V S

/-- No variational map occurs on the test side of the equivalence.
The reverse implication uses the actual empty and one-letter words. -/
theorem ward_iff (G : ℕ → Set Label) (span : ∀ k, Submodule.span ℂ (G k) = Label.dim k) :
    Checks R' n G ↔ ∃ d : Fin 2 → Module.End ℂ Label,
      WardBesideHalf P R' (install n d) ∧ Shift (install n d) := by
  constructor
  · intro h
    obtain ⟨d, eq, hd, _⟩ := reconstruct (observations R')
      (fun α => current R' (fun μ => n.J μ α)) Label.dim labelDim_mono
        label_exists_dim G (fun k => (span k).ge) h
    exact ⟨d, fun α => (flux_iff R' (fun μ => n.J μ α) (d α)).mpr (eq α), shift_pair n d hd⟩
  · rintro ⟨d, h, hd⟩ α k V hV
    have hv : V ∈ Label.dim k := by
      rw [← span k]
      exact Submodule.subset_span hV
    apply (finite_iff (observations R') (current R' (fun μ => n.J μ α))
      (D := Label.dim (k + 1)) V).mpr
    exact ⟨d α V, (hd α k V hv).1, (flux_iff R' (fun μ => n.J μ α) (d α)).mp (h α) V⟩

/-- A version with finite input lists fixed independently of the
programme, renormalization, selections and physical fields. -/
theorem finite_ward_criterion :
    ∃ G : ℕ → Finset Label, (∀ k, Submodule.span ℂ (G k : Set Label) = Label.dim k) ∧
      ∀ (P : Programme) (R' : Renormalization P.tr) (n : Names),
        Checks R' n (fun k => ↑(G k)) ↔ ∃ d : Fin 2 → Module.End ℂ Label,
          WardBesideHalf P R' (install n d) ∧ Shift (install n d) := by
  obtain ⟨G, hG⟩ := finite_generators Label.dim
  exact ⟨G, hG, fun _ R n => ward_iff R n _ hG⟩

end WardInterpolation.Native
end
