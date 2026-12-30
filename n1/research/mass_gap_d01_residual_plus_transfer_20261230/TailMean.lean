import MassLift.DoubleMean

/-! Preserve proportionality on just the regulators where it was given. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open LatticeGap LatticeDag LatticeDag.Symmetry LatticeDag.OneMap
open LatticeDag.BoundsSplit
variable {tr : Trajectory} {Z : Submodule ℂ Fam} {u : ℕ → ℕ → ℝ}
open Filter

def Agreement (u : ℕ → ℕ → ℝ) (M L : Label →ₗ[ℂ] Fam) : Prop :=
  ∀ᶠ i in atTop, ∀ᶠ N in atTop, ∀ V ∈ Label.dim 6, ∀ γ,
    M V i N γ = amp u (L V) i N γ

variable {M L : Label →ₗ[ℂ] Fam}

theorem Agreement.par (a : Agreement u M L) :
    Agreement u (OneMap.mean lpar fpar M) (OneMap.mean lpar fpar L) := by
  filter_upwards [a] with i ai
  filter_upwards [ai] with N h
  intro V hV γ
  rw [mean_apply,mean_apply,map_smul,map_add,amp_par]
  simp only [Pi.smul_apply,Pi.add_apply,Finsupp.smul_apply,Finsupp.add_apply,
    fpar_apply,h V hV γ,h _ (lpar_dim hV) γ]

theorem Agreement.refl (a : Agreement u M L) (μ : Fin 4) :
    Agreement u (OneMap.mean (lrefl μ) (frefl μ) M) (OneMap.mean (lrefl μ) (frefl μ) L) := by
  filter_upwards [a] with i ai
  filter_upwards [ai] with N h
  intro V hV γ
  rw [mean_apply,mean_apply,map_smul,map_add,amp_refl]
  simp only [Pi.smul_apply,Pi.add_apply,Finsupp.smul_apply,Finsupp.add_apply,
    frefl_apply,h V hV γ,h _ (lrefl_dim μ hV) γ]

/-- Here the second default prescription need not belong to the null
ideal or even to the field space of the first prescription. -/
theorem tail_maps {R : ℕ → Renormalization tr} {W : Submodule ℂ Fam}
    {S : ℕ → Renormalization (massless tr)}
    (r : Coherence R Z) (s : Coherence S W)
    (h : Agreement u (fam (R 6)) (fam (S 6))) :
    ∃ (A : Renormalization tr) (B : Renormalization (massless tr)),
      Glued R Z A ∧ Glued S W B ∧ Agreement u (fam A) (fam B) := by
  obtain ⟨M,L,⟨m,l,e⟩,mr,mp,lr,lp⟩ :=
    double_mean (fun M L => BaseMap R Z M ∧ BaseMap S W L ∧ Agreement u M L)
      (fun _ _ ⟨x,y,z⟩ => ⟨x.par r,y.par s,z.par⟩)
      (fun μ _ _ ⟨x,y,z⟩ => ⟨x.refl r μ,y.refl s μ,z.refl μ⟩)
      ⟨initial_map R Z,initial_map S W,h⟩
  obtain ⟨A,ha,ea⟩ := prescribed_base r (M := M) ⟨m.good,mr,mp⟩ m.base
  obtain ⟨B,hb,eb⟩ := prescribed_base s (M := L) ⟨l.good,lr,lp⟩ l.base
  refine ⟨A,B,ha,hb,?_⟩
  filter_upwards [e] with i ei
  filter_upwards [ei] with N en
  intro V hV γ
  rw [ea V hV,eb V hV]
  exact en V hV γ

#print axioms MassLift.Agreement
#print axioms MassLift.Agreement.par
#print axioms MassLift.Agreement.refl
#print axioms MassLift.tail_maps

end MassLift
end
