import SharedBoxes

/-!
# Cutoff refinement, physical volumes and the extensive common compensation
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
open Filter Topology MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 (linkMeasure)
variable {S : MagneticScales} {K : ℕ}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
local instance (a : Micro S) : NeZero a.side := ⟨(micro_side a).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
variable {x W R J r C a e : ℝ} {p : PatchChoice}
variable {v : Chosen p S C a r J R e} {w : VacuumTime S C a r W}
variable {b : Micro S} {z : Chain b.side S.n}
variable (A : Boxes S)

theorem base_spacing : S.a * ((32*3^A.i:ℕ):ℝ) = 1 := by
  rw [A.spacing,inv_mul_cancel₀ (by positivity)]

theorem fixed_side : S.period = (3:ℝ)^(periodIndex S.x A.i) := by
  rw [MagneticScales.period,A.side,Nat.cast_mul,Nat.cast_pow,A.spacing,Nat.cast_ofNat]
  field_simp

theorem physical_side (l j : ℕ) :
    ((A.physical l j).geometry.n:ℝ) * (A.physical l j).spacing = (3:ℝ)^l := by
  change (A.sideA l j:ℝ) * (S.a/(A.L:ℝ)^A.N j) = _
  have p : 0 < A.L := by unfold Boxes.L; positivity
  rw [Boxes.sideA,Boxes.terminal,A.spacing,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,
    Nat.cast_ofNat]
  field_simp
  ring

theorem common_density (l j : ℕ) :
    (A.fixed l j).u / (S.n:ℝ)^4 = A.u l j / (A.terminal l:ℝ)^4 := by
  have p := terminal_positive A l
  have q := S.hn
  rw [(shared_parameters A l j).2.2.2]
  field_simp
  ring

theorem scale_large : 1 < (A.L:ℝ) := by
  have p : 1 < A.L := one_lt_pow₀ (by decide : 1 < (3:ℕ)) A.kpos.ne'
  exact_mod_cast p

theorem depth_increases : Tendsto A.N atTop atTop := A.deeper.tendsto_atTop

theorem common_cutoff (l : ℕ) :
    Tendsto (fun j => (A.fixed l j).spacing) atTop (𝓝 0) ∧
    Tendsto (fun j => (A.physical l j).spacing) atTop (𝓝 0) := by
  have q := (tendsto_pow_atTop_atTop_of_one_lt (scale_large A)).comp (depth_increases A)
  exact ⟨tendsto_const_nhds.div_atTop q,tendsto_const_nhds.div_atTop q⟩

theorem growing_boxes (j : ℕ) :
    Tendsto (fun l => ((A.physical l j).geometry.n:ℝ) * (A.physical l j).spacing) atTop atTop := by
  simp_rw [physical_side]
  exact tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 3)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.base_spacing
#print axioms XuGap.MagneticGrid.fixed_side
#print axioms XuGap.MagneticGrid.physical_side
#print axioms XuGap.MagneticGrid.common_density
#print axioms XuGap.MagneticGrid.scale_large
#print axioms XuGap.MagneticGrid.depth_increases
#print axioms XuGap.MagneticGrid.common_cutoff
#print axioms XuGap.MagneticGrid.growing_boxes
