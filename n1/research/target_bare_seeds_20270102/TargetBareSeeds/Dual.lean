import TargetBareSeeds.Pieces

/-! One enumeration for a polynomial and its adjoint, before any orbit average or choice of fitted columns. -/

namespace TargetBareSeeds
noncomputable section
open Matrix Paper TargetReconstruction Filter Topology
open TargetProductBridge TargetReconstruction.Bounds
open scoped SchwartzMap
open TargetBareTransport
open TargetBareDifferences (D code family family_path family_reference Seeds)
open TargetBareClover (mixtures reference)
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X Y : RawArray p N Z} {ι : Bare →ₗ[ℂ] X.R} {κ : Bare →ₗ[ℂ] Y.R}
  {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ} {F : Seeds}
variable (h : IsBare X (mixtures F) ι) (k : IsBare Y (family p N F) κ)
open TargetBareDifferences (Axis Path)
variable {m : ℕ} {u w : Word Y.R} {f : Test}
open TargetBareDifferences (rotatePath reflected)

def reverseAxes : Equiv.Perm Path := rotatePath reflected

theorem reflected_piece {v v' : Bare} (e : BareReflected v v') (s : Path) :
    BareReflected (piece v s) (piece v' (reverseAxes s)) := by
  obtain ⟨τ,g⟩ := BareAdjoint.exists_adjoint
  apply (TargetBareDifferences.reflection_iff g _ _).mpr
  exact TargetBareDifferences.moved_part reflected s
    (TargetBareDifferences.moved_prepare reflected (TargetBareDifferences.adjoint_ok g)
      TargetBareDifferences.depth ((TargetBareDifferences.reflection_iff g _ _).mp e))

def dualTerm (X : RawArray p N Z) (a : Term X.R) : Term X.R :=
  (X.θ • a.1, reverseAxes a.2)

include h in
theorem dual_roster {v v' : Bare} (e : BareReflected v v') (l : Finset Path) :
    (roster ι v (Equiv.refl _) l).map (dualTerm X) = roster ι v' reverseAxes l := by
  simp only [roster,List.map_map,Function.comp_def,dualTerm,Equiv.refl_apply]
  congr 1
  funext s
  rw [h.adjoint _ _ (reflected_piece e s)]

def paired (v v' : Bare) :=
  live v ∪ (live v').map reverseAxes.symm.toEmbedding

theorem paired_first (v v' : Bare) :
    ∀ s ∈ live v, (Equiv.refl Path).symm s ∈ paired v v' :=
  fun _ hs => Finset.mem_union_left _ hs

theorem paired_second (v v' : Bare) :
    ∀ s ∈ live v', reverseAxes.symm s ∈ paired v v' :=
  fun s hs => Finset.mem_union_right _ (Finset.mem_map.mpr ⟨s,hs,rfl⟩)

end
end TargetBareSeeds

#print axioms TargetBareSeeds.reverseAxes
#print axioms TargetBareSeeds.reflected_piece
#print axioms TargetBareSeeds.dualTerm
#print axioms TargetBareSeeds.dual_roster
#print axioms TargetBareSeeds.paired
#print axioms TargetBareSeeds.paired_first
#print axioms TargetBareSeeds.paired_second
