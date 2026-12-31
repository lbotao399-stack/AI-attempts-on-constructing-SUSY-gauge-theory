import PstClaim

/-!
# Smooth profiles in a positive Euclidean time window
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace SmoothProfiles

open Recon PointProfiles
variable {κ : ℝ → Test} {r d : ℝ} {m : ℕ}

structure Window where
  lo : ℝ
  hi : ℝ
  pos : 0 < lo
  bound : lo ≤ hi

structure Probe (w : Window) where
  f : Test
  compact : HasCompactSupport f
  mass :
    letI : MeasurableSpace E4 := EuclideanSpace.instMeasurableSpaceReal (Fin 4)
    (∫ x, f x) = 0
  times : ∀ x ∈ tsupport f, w.lo ≤ x 0 ∧ x 0 ≤ w.hi

def clock (w : Window) (x : E4) : ℝ := max w.lo (min w.hi (x 0))

def space (x : E4) : E4 := x - x 0 • e0

def site (w : Window) (x : E4) : Site :=
  ⟨clock w x,w.pos.trans_le (le_max_left _ _),space x,by simp [space,e0]⟩

def plant (κ : ℝ → Test) (w : Window) (x : E4) : Test :=
  PointProfiles.shift (space x) (κ (clock w x))

def Kernels (κ : ℝ → Test) : Prop :=
  IsHeat κ ∧ ∀ w : Window, Continuous (plant κ w)

def Lift {w : Window} (κ : ℝ → Test) (f : Probe w) (g : Test) : Prop :=
  letI : MeasurableSpace E4 := EuclideanSpace.instMeasurableSpaceReal (Fin 4)
  ∀ l : Test →L[ℂ] ℂ, l g = ∫ x, f.f x * l (plant κ w x)

def KernelClaim : Prop := ∃ κ : ℝ → Test, Kernels κ

def LiftClaim : Prop :=
  ∀ {κ : ℝ → Test}, Kernels κ → ∀ {w : Window} (f : Probe w),
    ∃ g : Test, Lift κ f g

#print axioms SmoothProfiles.Window
#print axioms SmoothProfiles.Probe
#print axioms SmoothProfiles.clock
#print axioms SmoothProfiles.space
#print axioms SmoothProfiles.site
#print axioms SmoothProfiles.plant
#print axioms SmoothProfiles.Kernels
#print axioms SmoothProfiles.Lift
#print axioms SmoothProfiles.KernelClaim
#print axioms SmoothProfiles.LiftClaim
end SmoothProfiles
