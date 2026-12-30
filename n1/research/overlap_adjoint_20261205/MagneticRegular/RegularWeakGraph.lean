import RegularScaled

/-!
# The original physical Dirac action is skew on the core and has a closed maximal graph
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace ContDiff FourierTransform BigOperators ComplexConjugate
open MeasureTheory Topology Filter
open XuGap.NativePTransitions947 (Vec Shift shiftVec)
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.MagneticSpin947 (Spin)
open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin SU2)
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 5000

variable {ε : ℝ} {u f g : Vec → Fiber}
open XuGap.NativeGridCells947 (unitCell unitMeasure unitMeasure_probability)
local instance : IsProbabilityMeasure unitMeasure := unitMeasure_probability
open Metric
variable {k l : Shift} {K L : Set Vec}
open Module Submodule
variable {s : Selection} {X Y Z : CellSpace}
open XuGap.ActualFiniteSU2OverlapU01 (Op Config)
variable {n : ℕ} [NeZero n] {A : Config n} {B : ℝ}

theorem grid_inverse_zero (n : ℕ) [NeZero n] :
    Tendsto (fun j : ℕ => ((n*3^j:ℕ):ℂ)⁻¹) atTop (𝓝 0) := by
  have h : Tendsto (fun j : ℕ => n*3^j) atTop atTop := by
    refine tendsto_atTop_mono (fun j => Nat.le_mul_of_pos_left _ (NeZero.pos n)) ?_
    exact Nat.tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ)<3)
  have t := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp h
  simpa only [Function.comp_def,Complex.ofReal_inv,Complex.ofReal_natCast,Complex.ofReal_zero] using
    (Complex.continuous_ofReal.tendsto _).comp (tendsto_inv_atTop_zero.comp t)

def weakGraph (s : Selection) (X Y : CellSpace) : Prop :=
  ∀ v : twistedTests, ⟪X,testDirac s.ε v⟫_ℂ + ⟪Y,testColumn v⟫_ℂ = 0

theorem core_green (s : Selection) (v : twistedTests) :
    weakGraph s (testColumn v) (testDirac s.ε v) := by
  intro w
  obtain ⟨n,p,r⟩ := grid_start s
  haveI : NeZero n := ⟨p.ne'⟩
  obtain ⟨u,b⟩ := reg_graph_sequence r v
  obtain ⟨t,c⟩ := reg_graph_sequence r w
  have h := (grid_inverse_zero n).mul (b.inner (𝕜:=ℂ) c)
  rw [zero_mul] at h
  exact tendsto_nhds_unique ((u.inner (𝕜:=ℂ) c).add (b.inner (𝕜:=ℂ) t))
    (h.congr fun j => (reg_scaled_green (grid_product r (3^j)) v w).symm)

theorem graph_seq_closed {x y : ℕ → CellSpace} (h : ∀ j, weakGraph s (x j) (y j))
    (p : Tendsto x atTop (𝓝 X)) (q : Tendsto y atTop (𝓝 Y)) : weakGraph s X Y := by
  intro v
  refine tendsto_nhds_unique
    ((p.inner (𝕜:=ℂ) tendsto_const_nhds).add (q.inner (𝕜:=ℂ) tendsto_const_nhds)) ?_
  exact tendsto_const_nhds.congr fun j => (h j v).symm

theorem weak_unique (h : weakGraph s X Y) (k : weakGraph s X Z) : Y = Z := by
  apply sub_eq_zero.mp
  apply test_annihilator s
  intro f
  rw [inner_sub_left,sub_eq_zero]
  exact add_left_cancel ((h f).trans (k f).symm)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.grid_inverse_zero
#print axioms XuGap.MagneticGrid.core_green
#print axioms XuGap.MagneticGrid.graph_seq_closed
#print axioms XuGap.MagneticGrid.weak_unique
