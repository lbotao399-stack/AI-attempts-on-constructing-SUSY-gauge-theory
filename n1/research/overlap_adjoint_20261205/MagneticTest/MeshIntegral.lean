import MeshPeriod

/-!
# The elementary translated weights each have integral one over the number of sites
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

theorem cell_shift_integral (n : ℕ) [NeZero n] (s : ℝ) :
    (∫ t in Set.Icc (0:ℝ) 1, cellWeight n (t-s)) = ∫ t in Set.Icc (0:ℝ) 1, cellWeight n t := by
  have h : Function.Periodic (cellWeight n) 1 := fun x => by simpa using cell_period n x 1
  rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ←intervalIntegral.integral_of_le zero_le_one,←intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_right (cellWeight n)]
  simpa [sub_eq_add_neg,add_comm] using h.intervalIntegral_add_eq (-s) 0

theorem weight_integral (h : 2 < n) :
    (∫ t in Set.Icc (0:ℝ) 1, cellWeight n t) = (n:ℝ)⁻¹ := by
  have e (i : ZMod n) (_ : i ∈ univ) :
      IntegrableOn (fun t => cellWeight n (t-knot i)) (Set.Icc (0:ℝ) 1) :=
    ((cell_regular h).continuous.comp (continuous_id.sub continuous_const)).continuousOn.integrableOn_compact
      isCompact_Icc
  have b := integral_finset_sum univ e
  simp_rw [weight_total h,cell_shift_integral] at b
  have eq : 1 = (n:ℝ)*(∫ t in Set.Icc (0:ℝ) 1, cellWeight n t) := by
    simpa [ZMod.card] using b
  rw [←one_div,eq_div_iff (Nat.cast_ne_zero.mpr (NeZero.ne n)),mul_comm]
  exact eq.symm

theorem cube_integral (f : Fin 4 → ℝ → ℝ) :
    (∫ x in Set.Icc (0:MagCoord) 1, ∏ i, f i (x i)) = ∏ i, ∫ t in Set.Icc (0:ℝ) 1, f i t := by
  let g := fun i => (Set.Icc (0:ℝ) 1).indicator (f i)
  have e (x : MagCoord) : (Set.Icc (0:MagCoord) 1).indicator (fun x => ∏ i, f i (x i)) x =
      ∏ i, g i (x i) := by
    by_cases u : x ∈ Set.Icc (0:MagCoord) 1
    · rw [Set.indicator_of_mem u]
      exact prod_congr rfl fun i _ => (Set.indicator_of_mem (show x i ∈ Set.Icc (0:ℝ) 1 from
        ⟨u.1 i,u.2 i⟩) (f i)).symm
    rw [Set.indicator_of_not_mem u]
    have a : ¬∀ i, x i ∈ Set.Icc (0:ℝ) 1 := fun v => u ⟨fun i => (v i).1, fun i => (v i).2⟩
    obtain ⟨i,b⟩ := not_forall.mp a
    exact (prod_eq_zero (mem_univ i) (Set.indicator_of_not_mem b (f i))).symm
  rw [←integral_indicator measurableSet_Icc]
  simp_rw [e]
  rw [integral_fin_nat_prod_eq_prod (E:=fun _ => ℝ) g]
  exact prod_congr rfl fun _ _ => integral_indicator measurableSet_Icc

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.cell_shift_integral
#print axioms XuGap.MagneticGrid.weight_integral
#print axioms XuGap.MagneticGrid.cube_integral
