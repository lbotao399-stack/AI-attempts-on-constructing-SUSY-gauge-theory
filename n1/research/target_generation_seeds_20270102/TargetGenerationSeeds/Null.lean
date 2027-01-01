import TargetBareSeeds.Root
import TargetGenerationWords.Root

/-! The kernel uses all separated exterior words. It is available before the lower-field test for nullity can be used. -/

namespace TargetGenerationSeeds
noncomputable section
open Matrix Paper TargetReconstruction Filter Topology
open TargetGenerationWords TargetBareDifferences
open scoped SchwartzMap ContDiff
variable {V : Type} [AddCommGroup V] [Module ℂ V] {W : Word V → ℂ}
    {D' : Fin 4 → V →ₗ[ℂ] V} {A : ℕ → Set V} {x y : V}
def invisible (a : Words.SmearedLaws W) : Submodule ℂ V where
  carrier := {v | NullOn W ⊤ v}
  zero_mem' := by
    intro u w f _ h
    exact (insertLabel a h).map_zero
  add_mem' := by
    intro x y hx hy u w f _ h
    let L := insertLabel a h
    have b : L x = 0 := hx u w f (fun _ _ => Submodule.mem_top) (same_place h x)
    have c : L y = 0 := hy u w f (fun _ _ => Submodule.mem_top) (same_place h y)
    change L (x + y) = 0
    rw [map_add,b,c,add_zero]
  smul_mem' := by
    intro z x hx u w f _ h
    let L := insertLabel a h
    have b : L x = 0 := hx u w f (fun _ _ => Submodule.mem_top) (same_place h x)
    change L (z • x) = 0
    rw [map_smul,b,smul_zero]

theorem same (a : Words.SmearedLaws W) :
    x - y ∈ invisible a ↔
      ∀ (u v : Word V) (f : Test), Disjoined (u ++ (x,f) :: v) →
        W (u ++ (x,f) :: v) = W (u ++ (y,f) :: v) := by
  constructor
  · intro h u v f e
    have n : insertLabel a e (x-y) = 0 :=
      h u v f (fun _ _ => Submodule.mem_top) (same_place e _)
    rw [map_sub] at n
    exact sub_eq_zero.mp n
  · intro h u v f _ e
    change insertLabel a e (x-y) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr (h u v f (same_place e _))

theorem null_derivative (a : Words.SmearedLaws W) (m : moves W D')
    (h : x ∈ invisible a) (i : Fin 4) : D' i x ∈ invisible a := by
  intro u v f _ b
  rw [m u v f _ b]
  have beside : Beside ∅ (u ++ (x,f) :: v) :=
    ⟨same_place b _,fun _ _ => by simp⟩
  have shrink : Disjoined (u ++ (x,diffTest i f) :: v) :=
    (Lower.Passage.smaller beside (e' := (x,diffTest i f))
      (TargetProductBridge.tsupport_partialDeriv_subset _ _)).1
  exact neg_eq_zero.mpr (h u v _ (fun _ _ => Submodule.mem_top) shrink)

end
end TargetGenerationSeeds

#print axioms TargetGenerationSeeds.invisible
#print axioms TargetGenerationSeeds.same
#print axioms TargetGenerationSeeds.null_derivative
