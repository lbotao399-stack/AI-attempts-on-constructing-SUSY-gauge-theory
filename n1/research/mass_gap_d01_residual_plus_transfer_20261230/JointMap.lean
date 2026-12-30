import MassLift.ScaleMap

/-! Simultaneous symmetrization with different null spaces and a real multiplier. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open LatticeGap LatticeDag LatticeDag.Symmetry LatticeDag.OneMap
open LatticeDag.BoundsSplit
variable {tr : Trajectory} {Z : Submodule ℂ Fam} {u : ℕ → ℕ → ℝ}

/-- It suffices that the initial prescription agrees in the first quotient. -/
def Related {t : Trajectory} (Z : Submodule ℂ Fam) (u : ℕ → ℕ → ℝ)
    (A : Renormalization tr) (B : Renormalization t) : Prop :=
  ∀ V ∈ Label.dim 6, fam A V - amp u (fam B V) ∈ Z

theorem Coupled.related {t : Trajectory} {A : Renormalization tr} {B : Renormalization t}
    (h : Coupled u A B) : Related Z u A B := by
  intro V hV
  rw [h V hV,sub_self]
  exact zero_mem _

theorem coupled_maps {R : ℕ → Renormalization tr} {W : Submodule ℂ Fam}
    {S : ℕ → Renormalization (massless tr)}
    (r : Coherence R Z) (s : Coherence S W) (b : BoundedUnit u)
    (h : Related Z u (R 6) (S 6)) :
    ∃ (A : Renormalization tr) (B : Renormalization (massless tr)),
      Glued R Z A ∧ Glued S W B ∧ Coupled u A B := by
  obtain ⟨M,⟨good,hm⟩,mr,mp⟩ := exists_sym 6 (S 6) (W ⊓ Z.comap (amp u))
    (fun μ F hF => ⟨s.r μ F hF.1,by
      change amp u (frefl μ F) ∈ Z
      rw [amp_refl]
      exact r.r μ _ hF.2⟩)
    (fun F hF => ⟨s.p F hF.1,by
      change amp u (fpar F) ∈ Z
      rw [amp_par]
      exact r.p _ hF.2⟩)
    (fun μ V hV => ⟨s.refl 6 le_rfl μ V hV,by
      change amp u (fam (S 6) (lrefl μ V) - frefl μ (fam (S 6) V)) ∈ Z
      rw [map_sub,amp_refl]
      have k := sub_mem (r.refl 6 le_rfl μ V hV) (h _ (lrefl_dim μ hV))
      have e := add_mem k (r.r μ _ (h V hV))
      rwa [map_sub,sub_sub_sub_cancel_left,sub_add_sub_cancel] at e⟩)
    (fun V hV => ⟨s.par 6 le_rfl V hV,by
      change amp u (fam (S 6) (lpar V) - fpar (fam (S 6) V)) ∈ Z
      rw [map_sub,amp_par]
      have k := sub_mem (r.par 6 le_rfl V hV) (h _ (lpar_dim hV))
      have e := add_mem k (r.p _ (h V hV))
      rwa [map_sub,sub_sub_sub_cancel_left,sub_add_sub_cancel] at e⟩)
  have hg : Respects tr M := ⟨good,mr,mp⟩
  have hg' : Respects (massless tr) M := ⟨good,mr,mp⟩
  obtain ⟨A,ha,ea⟩ := prescribed_base r (hg.amp b) fun V hV => by
    have h₁ : amp u (M V - fam (S 6) V) ∈ Z := (hm V hV).2
    rw [map_sub] at h₁
    simpa only [sub_sub_sub_cancel_right,LinearMap.comp_apply] using sub_mem h₁ (h V hV)
  obtain ⟨B,hb,eb⟩ := prescribed_base s hg' fun V hV => (hm V hV).1
  exact ⟨A,B,ha,hb,fun V hV => by rw [ea V hV,eb V hV]; rfl⟩

#print axioms MassLift.Related
#print axioms MassLift.Coupled.related
#print axioms MassLift.coupled_maps

end MassLift
end
