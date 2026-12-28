import SlotCross

/-!
# The constant exterior reading on the physical plus fiber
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

def stencilList (L : List Stencil) (A : Config n) (f : Site n → ℝ) :=
  L.flatMap fun i => i.list A f

def flatForm (L : List Stencil) (z w : Fiber) :=
  (L.map fun i => i.test z w).sum

def stencilPrice (L : List Stencil) := (L.map Stencil.price).sum

def plusFiber (z : Fiber) := ∀ i, z i 2 = 0 ∧ z i 3 = 0

def colorForm (z w : Fiber) :=
  ∑ i : Fin 3, (star (z i 0)*star (w i 1) - star (z i 1)*star (w i 0))

def normalizedTest (L : List Stencil) := ∀ z w, plusFiber z → plusFiber w →
  flatForm L z w = colorForm z w

omit [NeZero n] in
theorem flat_read {L : List Stencil} (k : normalizedTest L) (f : Site n → ℝ)
    (hu : u ∈ physicalPlus n) (hv : v ∈ physicalPlus n) :
    (∑ x, (f x:ℂ)*flatForm L (u x) (v x)) = pairForm f u v := by
  conv_rhs => rw [pairForm,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  rw [k _ _ ((physicalPlus_iff u).mp hu x) ((physicalPlus_iff v).mp hv x),
    colorForm,mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [siteMinor,minorPair,unit_entry]

theorem stencil_sum (hn : 8 ≤ n) (p : 0 ≤ D) (h : loops (seam A) (D*(n:ℝ)⁻¹^2))
    (d : Band A B) (L : List Stencil) (pf : unitTest f)
    (hu : u ∈ missing d.F) (hv : v ∈ missing d.F)
    (a : ‖u‖ = 1) (b : ‖v‖ = 1) :
    ‖twoForm d (stencilList L A f) u v - ∑ x, (f x:ℂ)*flatForm L (u x) (v x)‖ ≤
      stencilPrice L*shiftPrice D B*(n:ℝ)⁻¹ := by
  induction L with
  | nil => simp [twoForm,stencilList,flatForm,stencilPrice]
  | cons i L ih =>
    rw [show stencilList (i::L) A f = i.list A f ++ stencilList L A f by
      simp only [stencilList,List.flatMap_cons],twoForm_append]
    have e (x : Site n) : flatForm (i::L) (u x) (v x) =
      i.test (u x) (v x) + flatForm L (u x) (v x) := rfl
    simp_rw [e,mul_add]
    rw [sum_add_distrib,add_sub_add_comm,show stencilPrice (i::L) = i.price+stencilPrice L
      from rfl,add_mul,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (short_sum hn p h d i pf hu hv a b) ih)

theorem stencil_error (hn : 8 ≤ n) (p : 0 ≤ D) (h : loops (seam A) (D*(n:ℝ)⁻¹^2))
    (d : Band A B) {L : List Stencil} (k : normalizedTest L) (pf : unitTest f)
    (hu : u ∈ missing d.F) (hv : v ∈ missing d.F)
    (a : ‖u‖ = 1) (b : ‖v‖ = 1) :
    ‖twoForm d (stencilList L A f) u v - pairForm f u v‖ ≤
      stencilPrice L*shiftPrice D B*(n:ℝ)⁻¹ := by
  rw [← flat_read k f hu.2 hv.2]
  exact stencil_sum hn p h d L pf hu hv a b

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.flat_read
#print axioms XuGap.MagneticGrid.stencil_sum
#print axioms XuGap.MagneticGrid.stencil_error
