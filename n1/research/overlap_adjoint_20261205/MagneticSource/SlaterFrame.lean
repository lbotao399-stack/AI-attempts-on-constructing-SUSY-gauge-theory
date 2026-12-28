import SlaterDet

/-!
# Norm, range and full graph of a prescribed ordered reading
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
variable [NeZero n] {U : Config n} {B D : ℝ} {s : Selection} {K : ℕ}
variable {d : Band U B} {T : BandSlope d}
open Matrix
variable {m : ℕ} {Z : Reading d m}

theorem right_norm (o : Ordered Z) (i : Fin m) : ‖Z.R (Pi.single i 1)‖ = 1 := by
  have h := o.coordinate i (Pi.single i 1)
  rw [inner_self_eq_norm_sq_to_K,Pi.single_eq_same] at h
  have e : ‖Z.R (Pi.single i 1)‖^2 = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow,Complex.ofReal_one]
    exact h
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [e,one_pow])

theorem right_filled (o : Ordered Z) : ‖filled (columns Z.R)‖ = 1 := by
  apply filled_norm
  · intro v hv
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
    exact right_norm o i
  · apply List.pairwise_ofFn.mpr
    intro i j h
    rw [o.coordinate,Pi.single_eq_of_ne h.ne]

theorem right_plus (o : Ordered Z) : ∀ v ∈ columns Z.R, v ∈ physicalPlus n := by
  intro v hv
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
  exact o.plus i

theorem right_range (h : Z.D.det ≠ 0) (v : Fin m → ℂ) : Z.R v ∈ outputSpace d := by
  let w := Z.D⁻¹ *ᵥ v
  have e : Z.D *ᵥ w = v := by
    unfold w
    rw [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h),one_mulVec]
  rw [←e,Z.read]
  exact relative_mem d _

theorem right_clear (h : Z.D.det ≠ 0) : ∀ v ∈ columns Z.R, v ∈ (missing d.F)ᗮ := by
  intro v hv
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
  have a := right_range h (Pi.single i 1)
  rw [outputSpace,read_range] at a
  exact a.1

def graphColumns (Z : Reading d m) := (columns Z.L).map (onFields (d.H+d.C₀))

theorem expand_graph (Z : Reading d m) (T : BandSlope d) :
    graphColumns Z = (List.ofFn (fun j => Z.R (fun i => Z.D i j))).map (fun u => u+T.X u) := by
  rw [graphColumns,columns,List.map_ofFn,List.map_ofFn]
  apply congrArg List.ofFn
  funext j
  have e := Z.read (Pi.single j 1)
  rw [mulVec_single_one] at e
  have a : onFields (d.H+d.C₀) (Z.L (Pi.single j 1)) ∈ occupied d.F := by
    rw [(band_graph d).2.1]
    exact LinearMap.mem_range_self _ _
  change Z.R (fun i => Z.D i j) = _ at e
  simp only [Function.comp_apply,e]
  exact (T.expansion _ a).symm

theorem graph_transport (Z : Reading d m) (T : BandSlope d) :
    Transported T.X (filled (graphColumns Z)) (Z.D.det • filled (columns Z.R)) := by
  rw [←slater_det]
  exact transported_list _ _ (expand_graph Z T)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.right_norm
#print axioms XuGap.MagneticGrid.right_filled
#print axioms XuGap.MagneticGrid.right_plus
#print axioms XuGap.MagneticGrid.right_range
#print axioms XuGap.MagneticGrid.right_clear
#print axioms XuGap.MagneticGrid.expand_graph
#print axioms XuGap.MagneticGrid.graph_transport
