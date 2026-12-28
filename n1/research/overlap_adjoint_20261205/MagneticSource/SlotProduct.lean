import SlotFlat

/-!
# One signed product of the two transported sources
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset
open XuGap.ActualFiniteSU2OverlapU01 (Config Site Op Slot)
open XuGap.ActualMagneticSignedPaths (Step stepVector opposite stepVector_opposite opposite_opposite axisBlocks)
open XuGap.ActualNativeTorusWeight (torusShift torusShift_add torusShift_zero)
open XuGap.ActualNativeSpinColorLift
open XuGap.ActualMagneticPathTransport
open XuGap.ActualNativeFinitePath
open XuGap.ActualNativeHaarWeights (Index indexLength)
open XuGap.ActualNativeInverseSum (liftFreq radius)
open XuGap.MagneticSpin947 (Spin)
variable {n : ℕ} [NeZero n] {A : Config n} {δ D : ℝ}
open XuGap.ActualNativeBandKernel (KOp KOp_weighted_summable KOp_weighted_uniform)
open XuGap.ActualNativeSobolev (freqEnergy freqEnergy_nonneg)
open XuGap.ActualNativeInverseSum (freq_comparison liftFreq_radius_pos invRadius invRadius_nonneg)
variable {M R : ℝ}

open XuGap.NativeFourierGradient947 (coordinateStep)
variable {B : ℝ} {d : Band A B} {u v w t : Fields n}
open Matrix
variable {s : Selection} {K : ℕ}
variable {f g : Site n → ℝ}
variable {L : List Stencil} {r b e : ℝ}

theorem coefficient_change {x y z a : ℂ} (p : ‖x-z‖ ≤ e) (q : ‖y-a‖ ≤ e)
    (u : ‖z‖ ≤ 1) (v : ‖a‖ ≤ 1) (h : e ≤ 1) :
    ‖x*y-z*a‖ ≤ 3*e := by
  have yb : ‖y‖ ≤ 2 := by
    have w := norm_sub_norm_le y a
    linarith
  have t := norm_sub_le_norm_sub_add_norm_sub (x*y) (z*y) (z*a)
  rw [←sub_mul,←mul_sub,norm_mul,norm_mul] at t
  exact t.trans ((add_le_add (_root_.mul_le_mul p yb (norm_nonneg _) ((norm_nonneg _).trans p))
    ((mul_le_of_le_one_left (norm_nonneg _) u).trans q)).trans_eq (by ring))

theorem stencil_product (hn : 8 ≤ n) (p : 0 ≤ D) (h : loops (seam A) (D*(n:ℝ)⁻¹^2))
    (d : Band A B) (k : normalizedTest L)
    (pf : unitTest f) (pg : unitTest g) (small : stencilPrice L*shiftPrice D B*(n:ℝ)⁻¹ ≤ 1)
    (hu : u ∈ missing d.F) (hv : v ∈ missing d.F)
    (hw : w ∈ missing d.F) (ht : t ∈ missing d.F)
    (nu : ‖u‖ = 1) (nv : ‖v‖ = 1) (nw : ‖w‖ = 1) (nt : ‖t‖ = 1) :
    ‖twoForm d (stencilList L A f) u v * twoForm d (stencilList L A g) w t -
      pairForm f u v * pairForm g w t‖ ≤
        3*(stencilPrice L*shiftPrice D B*(n:ℝ)⁻¹) := by
  exact coefficient_change (stencil_error hn p h d k pf hu hv nu nv)
    (stencil_error hn p h d k pg hw ht nw nt)
    ((form_bound pf _ _).trans_eq (by rw [nu,nv,one_mul]))
    ((form_bound pg _ _).trans_eq (by rw [nw,nt,one_mul])) small

theorem stencil_polar (hn : 8 ≤ n) (p : 0 ≤ D) (h : loops (seam A) (D*(n:ℝ)⁻¹^2))
    (d : Band A B) (k : normalizedTest L)
    (pf : unitTest f) (pg : unitTest g) (small : stencilPrice L*shiftPrice D B*(n:ℝ)⁻¹ ≤ 1)
    (hu : u ∈ missing d.F) (hv : v ∈ missing d.F)
    (hw : w ∈ missing d.F) (ht : t ∈ missing d.F)
    (nu : ‖u‖ = 1) (nv : ‖v‖ = 1) (nw : ‖w‖ = 1) (nt : ‖t‖ = 1) :
    ‖twoPair d (stencilList L A f) (stencilList L A g) u v w t -
      creationPair f g u v w t‖ ≤
        18*(stencilPrice L*shiftPrice D B*(n:ℝ)⁻¹) := by
  unfold twoPair creationPair
  refine (six_changes
    (stencil_product hn p h d k pf pg small hu hv hw ht nu nv nw nt)
    (stencil_product hn p h d k pf pg small hw ht hu hv nw nt nu nv)
    (stencil_product hn p h d k pf pg small hu hw hv ht nu nw nv nt)
    (stencil_product hn p h d k pf pg small hv ht hu hw nv nt nu nw)
    (stencil_product hn p h d k pf pg small hu ht hv hw nu nt nv nw)
    (stencil_product hn p h d k pf pg small hv hw hu ht nv nw nu nt)).trans_eq ?_
  ring

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.coefficient_change
#print axioms XuGap.MagneticGrid.stencil_product
#print axioms XuGap.MagneticGrid.stencil_polar
