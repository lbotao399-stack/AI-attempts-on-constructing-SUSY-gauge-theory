import Regularity.Chord
import Regularity.RampSlope
import ShortLift

/-!
# Smooth periodic tests with a plateau of fixed relative width
-/
noncomputable section
namespace XuGap.MagneticGrid.Regularity
open scoped InnerProductSpace BigOperators ContDiff
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
open Filter Topology MeasureTheory
open Matrix
open scoped Matrix.L2OpNorm ComplexConjugate
open XuGap.NativePTransitions947
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.MagneticSpin947 (Spin)
open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin SU2 fundamental colorBasis)
open Finset

open XuGap.NativeGridCells947 (unitCell unitMeasure unitMeasure_probability)


open Real
variable {δ : ℝ} {a x y : Vec}

def chordSum (a y : Vec) := ∑ i, chordSq (y i-a i)

def cap (a : Vec) (δ : ℝ) (y : Vec) := 1 - ramp (chordSum a y / δ^2)

theorem chord_smooth (a : Vec) : ContDiff ℝ ∞ (chordSum a) :=
  ContDiff.sum fun i _ => contDiff_const.sub
    (Real.contDiff_cos.comp (((contDiff_apply ℝ ℝ i).sub contDiff_const).mul contDiff_const))

theorem cap_smooth (a : Vec) (δ : ℝ) : ContDiff ℝ ∞ (cap a δ) :=
  contDiff_const.sub (ramp_smooth.comp ((chord_smooth a).div_const _))

theorem cap_bounds (a : Vec) (δ : ℝ) (x : Vec) : 0 ≤ cap a δ x ∧ cap a δ x ≤ 1 :=
  ⟨sub_nonneg.mpr (smoothTransition.le_one _),
    sub_le_self _ (smoothTransition.nonneg _)⟩

theorem cap_periodic (a : Vec) (δ : ℝ) : isPeriodic (cap a δ) := by
  intro y k
  have h : chordSum a (shiftedPoint y k) = chordSum a y := by
    apply sum_congr rfl
    intro i _
    rw [shiftedPoint,add_sub_right_comm,chord_period]
  rw [cap,cap,h]

theorem cap_plateau (p : 0 < δ) (h : dist x a ≤ δ/32) : cap a δ x = 1 := by
  have b : chordSum a x ≤ δ^2 := by
    calc
      chordSum a x ≤ ∑ _ : Fin 4, 32*(δ/32)^2 := by
        apply sum_le_sum
        intro i _
        have r := (dist_pi_le_iff (by positivity : 0 ≤ δ/32)).mp h i
        rw [Real.dist_eq] at r
        exact (chord_upper _).trans (mul_le_mul_of_nonneg_left
          (sq_le_sq.mpr (r.trans (le_abs_self _))) (by norm_num))
      _ ≤ _ := by
        rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
        push_cast
        nlinarith [sq_nonneg δ]
  rw [cap,ramp_low ((div_le_one (by positivity : 0<δ^2)).mpr b),sub_zero]

theorem cap_support (p : 0 < δ) (m : δ < 1/2) (e : y ∈ tsupport (cap a δ)) :
    ∃ z, liftBox δ a y z := by
  have h : tsupport (cap a δ) ⊆ {x | chordSum a x ≤ 2*δ^2} := by
    refine closure_minimal ?_ (isClosed_le (chord_smooth a).continuous continuous_const)
    intro x hx
    change chordSum a x ≤ 2*δ^2
    apply le_of_not_gt
    intro b
    apply hx
    rw [cap,ramp_high ((le_div_iff₀ (by positivity : 0 < δ^2)).mpr b.le),sub_self]
  have q : chordSum a y ≤ 2*δ^2 := h e
  have t (i : Fin 4) : cos (δ*(2*π)) ≤ cos ((y i-a i)*(2*π)) := by
    have u : chordSq (y i-a i) ≤ chordSum a y :=
      single_le_sum (f:=fun j => chordSq (y j-a j)) (fun _ _ => chord_nonneg _) (mem_univ i)
    have r := chord_lower p m
    unfold chordSq at r u
    nlinarith only [u,q,r,sq_nonneg δ]
  choose k b using fun i => reduced_cos p m (t i)
  exact ⟨k,b⟩

#print axioms XuGap.MagneticGrid.Regularity.chordSum
#print axioms XuGap.MagneticGrid.Regularity.cap
#print axioms XuGap.MagneticGrid.Regularity.chord_smooth
#print axioms XuGap.MagneticGrid.Regularity.cap_smooth
#print axioms XuGap.MagneticGrid.Regularity.cap_bounds
#print axioms XuGap.MagneticGrid.Regularity.cap_periodic
#print axioms XuGap.MagneticGrid.Regularity.cap_plateau
#print axioms XuGap.MagneticGrid.Regularity.cap_support

end XuGap.MagneticGrid.Regularity
