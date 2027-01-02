import ExactContacts.JetGrowth

/-!
# Passing the spatial and chiral laws to every derived column

The exchange of axes need not preserve sorted lists. All equalities
in sorted coordinates precede distribution over their orbits.
-/

noncomputable section
open LatticeGap LatticeDag.Symmetry LatticeDag.OneMap
open LatticeCharacter Recon.Quarter OrderedIndex TotalJets TensorJets
namespace ExactContacts.Jet

theorem fresh_plane {ρ σ : Fin 4} (h : ρ ≠ σ) {n : ℕ} {V : Label}
    (v : V ∈ fresh n (old n)) : lquarter ρ σ V ∈ fresh n (old n) := by
  refine ⟨lquarter_dim _ _ v.1,LinearMap.mem_ker.mpr ?_⟩
  rw [old_plane h,LinearMap.mem_ker.mp v.2,map_zero]

theorem fresh_phase {n : ℕ} {V : Label} (v : V ∈ fresh n (old n)) :
    lQuarter V ∈ fresh n (old n) := by
  refine ⟨lQuarter_dim _ _ v.1,LinearMap.mem_ker.mpr ?_⟩
  rw [old_phase,LinearMap.mem_ker.mp v.2,map_zero]

variable (ρ σ : Fin 4)

theorem turned_add {F G U V : Fam} (a : Turned ρ σ F G) (b : Turned ρ σ U V) :
    Turned ρ σ (F+U) (G+V) := by
  intro i N γ
  simp only [Pi.add_apply,Finsupp.add_apply,a i N γ,b i N γ,map_add,smul_add]

theorem turned_smul {F G : Fam} (c : ℂ) (a : Turned ρ σ F G) :
    Turned ρ σ (c • F) (c • G) := by
  intro i N γ
  simp only [Pi.smul_apply,Finsupp.smul_apply,a i N γ,map_smul]
  rw [smul_comm]

variable {tr : Trajectory} (J : ℕ → Renormalization tr) (b : Seeds J)

theorem completion_plane (p : ∀ n, QuarterCovariant (J n)) : PlaneLaw (completion J b) := by
  intro ρ σ h i N W γ
  let F := fam (completion J b)
  suffices ∀ V, Turned ρ σ (F V) (F (lquarter ρ σ V)) from this W i N γ
  refine propagate (C := fun V => Turned ρ σ (F V) (F (lquarter ρ σ V))) ?_ ?_ ?_ ?_ ?_
  · intro i N γ
    simp
  · intro V W v w
    rw [map_add,map_add,map_add]
    exact turned_add _ _ v w
  · intro z V v
    rw [map_smul,map_smul,map_smul]
    exact turned_smul _ _ z v
  · intro n V v
    unfold F
    rw [at_origin J b v,at_origin J b (fresh_plane h v)]
    exact fun _ _ _ => packed_plane (p _) ρ σ h _ _ _ _
  intro μ V v
  unfold F
  rw [D_plane,map_smul,(extension J b).1 μ V,(extension J b).1]
  exact turned_shift v μ

end ExactContacts.Jet
