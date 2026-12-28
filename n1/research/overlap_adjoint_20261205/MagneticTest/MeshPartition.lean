import MeshIntegral

/-!
# A single smooth compact profile translated to every mesh center
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
open Filter Topology MeasureTheory Real
open scoped ContDiff
open XuGap.MagneticMixedDerivatives947 (MagCoord)
variable {ρ : ℝ} {K : ℕ} {x y : MagCoord}
open XuGap.ActualFiniteSU2OverlapU01 (linkMeasure)
variable {S : MagneticScales} {b : Micro S}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
local instance (a : Micro S) : NeZero a.side := ⟨(micro_side a).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance

set_option synthInstance.maxHeartbeats 200000
open scoped Classical
variable [NeZero n] {m : ℕ} {s t r : ℝ}

def meshPoint (u : FlatSite n) : MagCoord := fun i => knot (u i)
def meshCell (n : ℕ) [NeZero n] (x y : MagCoord) := ∏ i, cellWeight n (y i-x i)
def cellVolume (S : MagneticScales) (n : ℕ) := S.period^4*(n:ℝ)⁻¹^4

theorem mesh_inside (u : FlatSite n) : meshPoint u ∈ Set.Icc (0:MagCoord) 1 :=
  ⟨fun i => (knot_cell (u i)).1,fun i => (knot_cell (u i)).2.le⟩

theorem mesh_mass (h : 2 < n) (S : MagneticScales) (x : MagCoord) :
    profileMass S (meshCell n x) = cellVolume S n := by
  unfold profileMass meshCell cellVolume
  rw [cube_integral (fun i t => cellWeight n (t-x i))]
  simp only [cell_shift_integral,weight_integral h,prod_const,card_univ,Fintype.card_fin]

theorem mesh_sum (h : 2 < n) (y : MagCoord) :
    ∑ u : FlatSite n, meshCell n (meshPoint u) y = 1 := by
  rw [show (∑ u : FlatSite n, meshCell n (meshPoint u) y) =
    ∏ i, ∑ j : ZMod n, cellWeight n (y i-knot j) from
      (Fintype.prod_sum (κ:=fun _ : Fin 4 => ZMod n) (fun i j => cellWeight n (y i-knot j))).symm]
  simp only [weight_total h,prod_const_one]

theorem mesh_nonneg (h : 2 < n) (x y : MagCoord) : 0 ≤ meshCell n x y :=
  prod_nonneg fun _ _ => weight_pos h _

theorem mesh_regular (h : 2 < n) (x : MagCoord) : ContDiff ℝ ∞ (meshCell n x) :=
  contDiff_prod fun i _ => (cell_regular h).comp ((contDiff_apply ℝ ℝ i).sub contDiff_const)

theorem mesh_periodic (n : ℕ) [NeZero n] (x : MagCoord) : isPeriodic (meshCell n x) := by
  intro y z
  apply prod_congr rfl
  intro i _
  change cellWeight n (y i+(z i:ℝ)-x i) = _
  rw [add_sub_right_comm,cell_period]

theorem mesh_short (h : 2 < n) (q : meshCell n x y ≠ 0) :
    ∃ z, liftBox (n:ℝ)⁻¹ x y z := by
  choose z hz using fun i => weight_support h
    (show cellWeight n (y i-x i) ≠ 0 from prod_ne_zero_iff.mp q i (mem_univ i))
  exact ⟨z,hz⟩

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.mesh_inside
#print axioms XuGap.MagneticGrid.mesh_mass
#print axioms XuGap.MagneticGrid.mesh_sum
#print axioms XuGap.MagneticGrid.mesh_nonneg
#print axioms XuGap.MagneticGrid.mesh_regular
#print axioms XuGap.MagneticGrid.mesh_periodic
#print axioms XuGap.MagneticGrid.mesh_short
