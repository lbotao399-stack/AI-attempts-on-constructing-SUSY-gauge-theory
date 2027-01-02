import ExactContacts.JetAxes
import TotalJets.Splitting
import LatticeCharacter.Parity
import LatticeGap.Checks.Bilinear

/-!
# Independent columns stable under all three actions

At weight six there are no old or differentiated columns.
In particular the chiral mass can be kept with its original
positive field normalization when extending to every derivative.
-/

noncomputable section
open LatticeGap LatticeDag.Symmetry LatticeCharacter Recon.Quarter TotalJets
namespace ExactContacts.Jet

variable {n : ℕ} {V : Label}

theorem covered (μ : Fin 4) (h : V ∈ Label.dim n) : D μ V ∈ cover n :=
  in_cover.mpr ⟨0,zero_mem _,Pi.single μ V,single_mem μ h,by rw [zero_add,divD_single]⟩

theorem cover_plane (ρ σ : Fin 4) (h : V ∈ cover n) : lquarter ρ σ V ∈ cover n := by
  obtain ⟨A,i,U,j,rfl⟩ := in_cover.mp h
  rw [map_add,divD_apply,map_sum]
  refine add_mem (old_covered n (lquarter_dim _ _ i)) (Submodule.sum_mem _ fun μ _ => ?_)
  rw [D_plane]
  exact Submodule.smul_mem _ _ (covered _ (lquarter_dim _ _ (mem_vec.mp j μ)))

theorem cover_phase (h : V ∈ cover n) : lQuarter V ∈ cover n := by
  obtain ⟨A,i,U,j,rfl⟩ := in_cover.mp h
  rw [map_add,divD_apply,map_sum]
  refine add_mem (old_covered n (lQuarter_dim _ _ i)) (Submodule.sum_mem _ fun μ _ => ?_)
  rw [D_phase]
  exact covered _ (lQuarter_dim _ _ (mem_vec.mp j μ))

local instance coverFinite (n : ℕ) : FiniteDimensional ℂ (cover n) :=
  Submodule.finiteDimensional_of_le (cover_le n)

def old (n : ℕ) : Module.End ℂ Label := proj (cover n)

theorem old_phase (n : ℕ) (V : Label) : old n (lQuarter V) = lQuarter (old n V) :=
  proj_action (L := cover n) (T := lQuarter) label_phase (fun _ => cover_phase) V

theorem old_plane {ρ σ : Fin 4} (h : ρ ≠ σ) (n : ℕ) (V : Label) :
    old n (lquarter ρ σ V) = lquarter ρ σ (old n V) :=
  proj_action (L := cover n) (T := lquarter ρ σ) (label_plane_metric h)
    (fun _ => cover_plane ρ σ) V

theorem split (n : ℕ) : Split n (old n) := by
  refine ⟨part_in (cover n),fun _ => proj_fixes (cover n),fun i V => ?_,fun V => ?_⟩
  · exact proj_action (L := cover n) (T := lrefl i) (label_reflection i)
      (fun _ => cover_refl i) V
  rw [← square,old_phase,old_phase,square]

theorem old_four (V : Label) : old 4 V = 0 := by
  obtain ⟨A,h,U,t,e⟩ := in_cover.mp ((split 4).onto V)
  change A ∈ Label.dim 5 at h
  have a : A = 0 := by simpa only [labelDim_five,Submodule.mem_bot] using h
  have u : U = 0 := by
    funext μ
    have g : U μ ∈ Label.dim 5 := labelDim_mono (by decide : 4 ≤ 5) (mem_vec.mp t μ)
    simpa only [labelDim_five,Submodule.mem_bot] using g
  rw [← e,a,u,map_zero,zero_add]

end ExactContacts.Jet
