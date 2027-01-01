import TargetBareDifferences.Wiring

/-! Linear maps on the specified adjoin algebra, not on all functions of the links. -/

namespace TargetBareDifferences
noncomputable section
open Matrix Paper TargetReconstruction

abbrev ComponentID := Point × Fin 4 × Fin 3
abbrev End := Module.End ℂ Bare

def relabel (r : ComponentID → ComponentID) : Gluinos →ₐ[ℂ] Gluinos :=
  ExteriorAlgebra.map (Finsupp.linearCombination ℂ fun q => Finsupp.single (r q) 1)

theorem relabel_generator (r : ComponentID → ComponentID) (q : ComponentID) :
    relabel r (bareGluino q) = bareGluino (r q) := by
  simp [relabel, bareGluino, ExteriorAlgebra.map_apply_ι]

def replaceBy (f : Links → Links) (r : ComponentID → ComponentID) :
    (Links → Gluinos) →ₐ[ℂ] (Links → Gluinos) :=
  AlgHom.pi fun U => (relabel r).comp (Pi.evalAlgHom ℂ (fun _ : Links => Gluinos) (f U))

theorem replace_stable {f : Links → Links} (h : Wires f) (r : ComponentID → ComponentID) :
    Bare ≤ Bare.comap (replaceBy f r) := by
  apply Algebra.adjoin_le
  rintro _ (⟨⟨e,a,b⟩, rfl⟩ | ⟨q,rfl⟩)
  · have t : replaceBy f r (BareTurned.entry e a b) =
        fun U => algebraMap ℂ Gluinos ((f U e).val a b) := by
      funext U; exact (relabel r).commutes _
    change replaceBy f r (BareTurned.entry e a b) ∈ Bare
    rw [t]
    rcases h e with ⟨d,hd⟩|⟨x,hx⟩
    · simp only [hd]
      exact BareTurned.entry_mem d a b
    · simp only [hx]
      exact Bare.algebraMap_mem (x.val a b)
  · change (fun _ : Links => relabel r (bareGluino q)) ∈ Bare
    simp only [relabel_generator]
    exact Algebra.subset_adjoin (Or.inr ⟨r q,rfl⟩ : (fun _ : Links => bareGluino (r q)) ∈ letters)

def substitute {f : Links → Links} (h : Wires f) (r : ComponentID → ComponentID) : End :=
  ((replaceBy f r).comp Bare.val).codRestrict Bare
    (fun v => replace_stable h r v.property) |>.toLinearMap

theorem rename_id : relabel id = AlgHom.id ℂ Gluinos := by
  apply ExteriorAlgebra.hom_ext
  apply Finsupp.basisSingleOne.ext
  intro q
  exact relabel_generator id q

def plug {f : Links → Links} (h : Wires f) : End := substitute h id

theorem plug_read {f : Links → Links} (h : Wires f) (v : Bare) (U : Links) :
    (plug h v).val U = v.val (f U) := by
  change relabel id (v.val (f U)) = _
  rw [rename_id]
  rfl

end
end TargetBareDifferences

#print axioms TargetBareDifferences.ComponentID
#print axioms TargetBareDifferences.End
#print axioms TargetBareDifferences.relabel
#print axioms TargetBareDifferences.relabel_generator
#print axioms TargetBareDifferences.replaceBy
#print axioms TargetBareDifferences.replace_stable
#print axioms TargetBareDifferences.substitute
#print axioms TargetBareDifferences.rename_id
#print axioms TargetBareDifferences.plug
#print axioms TargetBareDifferences.plug_read
