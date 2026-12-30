import SliPlace
import SkrDouble
import PvwWord

/-!
# Two insertions on the positive half and their invariant pairings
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
variable {w : Window} {f : Probe w} {g : Test}
variable {T : Theory}
variable {A : ∀ k, (Fin k → T.L) → (Fin k → Fin 4 → ℂ) → T.U.smooth}

def block (A : ∀ k, (Fin k → T.L) → (Fin k → Fin 4 → ℂ) → T.U.smooth)
    (r d : ℝ) (w : Window) (W V : T.L) (x y : E4) : T.H :=
  factor r • pairVector A r (d - clock w x) W V (site w x) (site w y)

theorem block_cont (a : PointField T κ A) (hr : 0 < r) (hd : w.hi < d) (W V : T.L) :
    Continuous fun z : E4 × E4 => block A r d w W V z.1 z.2 :=
  continuous_const.smul ((a.cont 2 ![T.star W,V]).comp_continuous
    (positive_cont r d w) (fun z => positive_tube hr hd z.1 z.2))

theorem block_value (b : Core T) (hk : IsHeat κ) (a : PointField T κ A)
    (hr : 0 < r) (hd : w.hi < d) (W V : T.L) {u : T.U.smooth} (hu : Fixed T u)
    (x y : E4) :
    ⟪(u : T.H),block A r d w W V x y⟫_ℂ =
      ⟪atom κ r w W u x,atom κ r w V T.Ω y⟫_ℂ := by
  rw [block,inner_smul_right,pair_value b hk a hr (gap hd x) W V _ _ hu,
    atom,atom,inner_smul_left,inner_smul_right,← mul_assoc]
  rfl

theorem block_integral (b : Fields T) (sp : T.U.SpectrumIn forwardCone)
    (hk : IsHeat κ) (a : PointField T κ A) (h : Lift κ f g)
    (hr : 0 < r) (hd : w.hi < d) (W V : T.L) {u : T.U.smooth} (hu : Fixed T u) :
    ⟪(u : T.H),assemble f.f (block A r d w W V)⟫_ℂ =
      ⟪(T.field W (PointProfiles.dilate r g) u : T.H),
        (T.field V (PointProfiles.dilate r g) T.Ω : T.H)⟫_ℂ := by
  rw [assemble_right f (block_cont a hr hd W V),
    left_average (field_average b sp hk h hr W hu)]
  have t := field_average b sp hk h hr V b.vacuum_trans
  unfold Average at t
  simp only [t,block_value (PointProfiles.core b sp) hk a hr hd W V hu]

#print axioms SmoothProfiles.block
#print axioms SmoothProfiles.block_cont
#print axioms SmoothProfiles.block_value
#print axioms SmoothProfiles.block_integral
end SmoothProfiles
