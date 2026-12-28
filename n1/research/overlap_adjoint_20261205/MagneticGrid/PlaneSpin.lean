import PlaneAdjoint
import XuGap.MagneticSpin947

/-!
# Exact four-component Clifford square in a charged Fourier sector
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Module Submodule Finset
variable {ι κ : Type} [Fintype ι] [Fintype κ]
  {L M : ℕ}
  (p : Orbit ι L) (q : Orbit κ M)

open XuGap.MagneticSpin947 (Spin gamma g1 g2 g3 g4)
abbrev Section (ι : Type) [Fintype ι] := Grid ι Spin

variable {α : Type} [Fintype α]
def entry (i : Fin 4) : Section α →ₗ[ℂ] Line α where
  toFun u := asSite.symm fun x => u x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem entry_apply (i : Fin 4) (u : Section α) (x : α) :
    entry i u x = u x i := rfl

theorem norm_split (u : Section α) : ‖u‖^2 = ∑ i, ‖entry i u‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [PiLp.norm_sq_eq_of_L2,entry_apply]
  rw [sum_comm]

def stack (f : Fin 4 → Line α) : Section α :=
  asSite.symm fun x => asSite.symm fun i => f i x

theorem stack_entry (f : Fin 4 → Line α) (i : Fin 4) : entry i (stack f) = f i := rfl

def orbitSlash (u : Section (ι × κ)) : Section (ι × κ) :=
  stack ![-(secondPlane q true (entry 1 u) + firstPlane p true (entry 2 u)),
          secondPlane q false (entry 0 u) - firstPlane p true (entry 3 u),
           firstPlane p false (entry 0 u) + secondPlane q true (entry 3 u),
           firstPlane p false (entry 1 u) - secondPlane q false (entry 2 u)]

def spinPrice (b c : Bool) (u : Line (ι × κ)) :=
  ‖firstPlane p b u‖^2 + ‖secondPlane q c u‖^2

theorem orbit_square (u : Section (ι × κ)) :
    ‖orbitSlash p q u‖^2 =
      spinPrice p q false false (entry 0 u) +
      spinPrice p q false true (entry 1 u) +
      spinPrice p q true false (entry 2 u) +
      spinPrice p q true true (entry 3 u) := by
  have h := planes_cross p q false true (entry 0 u) (entry 3 u)
  have g := planes_cross p q false false (entry 1 u) (entry 2 u)
  rw [norm_split,Fin.sum_univ_four,orbitSlash]
  simp [stack_entry,spinPrice]
  rw [← neg_add_rev,norm_neg,norm_add_sq (𝕜:=ℂ),norm_add_sq (𝕜:=ℂ),
    norm_sub_sq (𝕜:=ℂ),norm_sub_sq (𝕜:=ℂ),h,g]
  simp only [Bool.not_true,Bool.not_false]
  ring

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.entry_apply
#print axioms XuGap.MagneticGrid.norm_split
#print axioms XuGap.MagneticGrid.stack_entry
#print axioms XuGap.MagneticGrid.orbit_square
