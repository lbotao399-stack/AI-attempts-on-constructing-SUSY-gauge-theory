import LieSlot
import Admission

/-!
# Lifted elementary and full-period curvature slots
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Matrix
open scoped Matrix.L2OpNorm
open XuGap.NativePTransitions947 (Mat)
open XuGap.ActualFiniteSU2OverlapU01 (Site Config SU2 advance fundamental colorBasis)
open XuGap.ActualMagneticSignedPaths (Step)
variable {n : ℕ} [NeZero n]

def endSite : List Step → Site n → Site n
  | [],x => x
  | s::p,x => endSite p (neighbor x s)

def pathProduct (A : Config n) : List Step → Site n → SU2
  | [],_ => 1
  | s::p,x => carry (seam A) x s * pathProduct A p (neighbor x s)

/-- The coordinate is read at the first site of the based path.
An ordinary square is the true lifted square, before the central
cancellation that is only valid in the adjoint representation. -/
inductive LoopSlot (n : ℕ) where
  | localSquare (x : Site n) (p : List Step) (i j : Fin 4) (diff : i ≠ j) (k : Fin 3)
  | winding (x : Site n) (p : List Step) (s : Step) (k : Fin 3)

def LoopSlot.long : LoopSlot n → Bool
  | .localSquare _ _ _ _ _ _ => false
  | .winding _ _ _ _ => true

def LoopSlot.read (A : Config n) : LoopSlot n → ℂ
  | .localSquare x p i j _ k =>
    let g := pathProduct A p x
    let u := special (coverSquare A (endSite p x) i j) (cover_SU _ _ _ _)
    ↑(lieSlot (g*u*g⁻¹) k)
  | .winding x p s k =>
    let g := pathProduct A p x
    let u := pathProduct A (List.replicate n s) (endSite p x)
    ↑(lieSlot (g*u*g⁻¹) k)

variable {s : Selection} {A : Config n}
theorem loop_absolute (A : Config n) (z : LoopSlot n) : ‖z.read A‖ ≤ 1 := by
  cases z <;> rw [LoopSlot.read,Complex.norm_real,Real.norm_eq_abs] <;> exact lie_unit _ _

theorem loop_small (q : A ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4))
    (z : LoopSlot n) (h : z.long = false) : ‖z.read A‖ ≤ chartPrice s*(n:ℝ)⁻¹^2 := by
  cases z with
  | winding => cases h
  | localSquare x p i j ne k =>
    rw [LoopSlot.read,Complex.norm_real,Real.norm_eq_abs]
    exact (based_chord _ _ _).trans ((patch_bound s.ε).choose_spec.2 n A q (endSite p x) i j ne)

theorem loop_factor (q : A ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4))
    (z : LoopSlot n) (b : Bool) (h : z.long = true → b = true) :
    ‖z.read A‖ ≤ if b then 1 else chartPrice s*(n:ℝ)⁻¹^2 := by
  split
  · exact loop_absolute _ _
  · exact loop_small q z (Bool.eq_false_iff.mpr (mt h (by assumption)))

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.loop_absolute
#print axioms XuGap.MagneticGrid.loop_small
#print axioms XuGap.MagneticGrid.loop_factor
