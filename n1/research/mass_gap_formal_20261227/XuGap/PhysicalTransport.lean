import XuGap.AdjointShift
import XuGap.WilsonKernel

/-!
# The full lattice spin transport

The ordered tensor factors here are spin, site, colour. Reordering
the spin and site factors is performed only on entire colour triples.
The matrix dimension is exactly twelve times the number of sites.
-/

noncomputable section
open Matrix
open scoped Matrix.L2OpNorm Kronecker Quaternion
namespace XuGap

abbrev FullSlot (n : ℕ) := ChiralPair × SiteColor n

variable {n : ℕ} [NeZero n]

theorem fullSlot_count (n : ℕ) [NeZero n] :
    Fintype.card (FullSlot n) = 12 * n ^ 4 := by
  simp only [FullSlot, SiteColor, ChiralPair, Fintype.card_prod, Fintype.card_fin, boxSite_count]
  ring

def fullShift (U : BoxGauge n) (i : Fin 4) : CBlock (FullSlot n) :=
  (1 : CBlock ChiralPair) ⊗ₖ adjShift U i

def liftSpin (n : ℕ) [NeZero n] (A : CBlock ChiralPair) : CBlock (FullSlot n) :=
  A ⊗ₖ (1 : CBlock (SiteColor n))

theorem fullShift_unitary (U : BoxGauge n) (i : Fin 4) :
    fullShift U i ∈ unitary _ := by
  have h := adjShift_unitary U i
  simp only [unitary.mem_iff, fullShift, tensorStar, star_one, ← mul_kronecker_mul, one_mul,
    unitary.star_mul_self_of_mem h, unitary.mul_star_self_of_mem h, one_kronecker_one,
    and_self]

omit [NeZero n] in
theorem fullShift_continuous (i : Fin 4) : Continuous (fun U : BoxGauge n => fullShift U i) := by
  apply continuous_matrix
  intro a b
  have h : Continuous (fun U : BoxGauge n => adjShift U i a.2 b.2) :=
    (continuous_apply b.2).comp ((continuous_apply a.2).comp (adjShift_continuous _))
  exact continuous_const.mul h

omit [NeZero n] in
theorem fullShift_real (U : BoxGauge n) (i : Fin 4) : barBlock (fullShift U i) = fullShift U i := by
  rw [fullShift, tensorBar, barBlock_one,
    show barBlock (adjShift U i) = adjShift U i from Matrix.ext (adjShift_real U i)]

theorem fullShift_liftSpin (U : BoxGauge n) (i : Fin 4) (A : CBlock ChiralPair) :
    Commute (fullShift U i) (liftSpin n A) := by
  unfold Commute SemiconjBy fullShift liftSpin
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, one_mul, mul_one, mul_one]

theorem liftSpin_star (A : CBlock ChiralPair) : star (liftSpin n A) = liftSpin n (star A) := by
  rw [liftSpin, tensorStar, star_one, liftSpin]

theorem liftSpin_mul (A B : CBlock ChiralPair) :
    liftSpin n A * liftSpin n B = liftSpin n (A * B) := by
  simp only [liftSpin, ← mul_kronecker_mul, one_mul]

theorem liftSpin_neg (A : CBlock ChiralPair) : liftSpin n (-A) = -liftSpin n A := by
  rw [liftSpin, tensorNegLeft, liftSpin]

theorem liftSpin_one : liftSpin n 1 = 1 := by rw [liftSpin, one_kronecker_one]

theorem liftSpin_bar (A : CBlock ChiralPair) :
    barBlock (liftSpin n A) = liftSpin n (barBlock A) := by
  rw [liftSpin, tensorBar, barBlock_one, liftSpin]

def physicalFrame (U : BoxGauge n) : SpinTransport (FullSlot n) where
  step := fullShift U
  spin i := liftSpin n (boxGamma i)
  grade := liftSpin n boxChir
  step_unitary := fullShift_unitary U
  spin_star i := by rw [liftSpin_star, boxGamma_star]
  spin_square i := by rw [liftSpin_mul, boxGamma_square, liftSpin_one]
  spin_exchange := by
    intro i j h
    rw [liftSpin_mul, boxGamma_swap _ _ h, liftSpin_neg, liftSpin_mul]
  grade_star := by rw [liftSpin_star, boxChir_star]
  grade_square := by rw [liftSpin_mul, boxChir_square, liftSpin_one]
  grade_spin i := by rw [liftSpin_mul, boxChir_odd, liftSpin_neg, liftSpin_mul]
  step_spin i _ := fullShift_liftSpin U i _
  step_grade i := fullShift_liftSpin U i _

theorem fullShift_no_fixed (i : Fin 4) (v : FullSlot n → ℂ)
    (h : fullShift 1 i *ᵥ v = v) : v = 0 := by
  rw [fullShift, identity_kronecker_edge] at h
  funext ⟨a,x⟩
  have hloc : adjShift (1 : BoxGauge n) i *ᵥ (fun y => v (a,y)) = (fun y => v (a,y)) := by
    funext y
    simpa only [edgeMatrix_mulVec, id_eq] using congrFun h (a,y)
  exact congrFun (adjShift_no_fixed _ _ hloc) x

end XuGap

#print axioms XuGap.fullSlot_count
#print axioms XuGap.fullShift_unitary
#print axioms XuGap.fullShift_continuous
#print axioms XuGap.fullShift_real
#print axioms XuGap.fullShift_liftSpin
#print axioms XuGap.liftSpin_star
#print axioms XuGap.liftSpin_mul
#print axioms XuGap.liftSpin_neg
#print axioms XuGap.liftSpin_one
#print axioms XuGap.liftSpin_bar
#print axioms XuGap.fullShift_no_fixed
