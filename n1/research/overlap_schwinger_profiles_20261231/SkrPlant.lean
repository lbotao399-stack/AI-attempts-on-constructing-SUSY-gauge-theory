import SkrClaim
import PmvOne
import Recon.Proof.PointKernels

/-!
# A continuous family of Schwartz lifts from the one-point kernel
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

theorem clock_pos (w : Window) (x : E4) : 0 < clock w x := w.pos.trans_le (le_max_left _ _)

theorem clock_le (w : Window) (x : E4) : clock w x ≤ w.hi :=
  max_le w.bound (min_le_left _ _)

theorem clock_eq {w : Window} (f : Probe w) {x : E4} (hx : x ∈ tsupport f.f) :
    clock w x = x 0 := by
  rw [clock,min_eq_right (f.times x hx).2,max_eq_right (f.times x hx).1]

theorem clock_cont (w : Window) : Continuous (clock w) := by
  unfold clock
  fun_prop

theorem space_cont : Continuous space := by
  unfold space
  fun_prop

theorem site_cont (w : Window) :
    Continuous fun x : E4 => point (clock w x) (space x) := by
  refine continuous_pi fun j => continuous_pi fun μ => ?_
  simp only [point,Recon.up]
  split <;> have := clock_cont w <;> have := space_cont <;> fun_prop

theorem kernels : KernelClaim := by
  obtain ⟨κ,hκ,R,z,c,_,r⟩ := pointKernels
  refine ⟨κ,hκ,fun w => ?_⟩
  let e := (ContinuousLinearEquiv.funUnique (Fin 1) ℝ E4).symm
  let u : 𝓢(Fin 1 → E4, ℂ) →L[ℂ] Test := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e
  have t := (c 1).1.comp_continuous (site_cont w) (fun x => point_mem (clock_pos w x) (space x))
  refine (u.continuous.comp t).congr ?_
  intro x
  ext y
  change R 1 (point (clock w x) (space x)) (e y) = κ (clock w x) (y - space x)
  rw [point_cons,r 0 _ (clock_pos w x) _ (fun i j hij => by omega),z,mul_one]
  rfl

#print axioms SmoothProfiles.clock_pos
#print axioms SmoothProfiles.clock_le
#print axioms SmoothProfiles.clock_eq
#print axioms SmoothProfiles.clock_cont
#print axioms SmoothProfiles.space_cont
#print axioms SmoothProfiles.site_cont
#print axioms SmoothProfiles.kernels
end SmoothProfiles
