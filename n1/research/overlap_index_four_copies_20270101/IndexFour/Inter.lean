import IndexFour.InterColour
import WilsonCompare.Comparison

noncomputable section
namespace IndexFour.Inter
open scoped Matrix Kronecker BigOperators Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1GaugeAdmissionU01
open Matrix
open XuGap.ActualU1BlockShiftU01
open XuGap.ActualU1WilsonFrameU01

variable {X A B C : Type} [DecidableEq X]

/-- Rectangular version of a shift, allowing different input and output colours. -/
def rect (p : Equiv.Perm X) (f : X → Matrix A B ℂ) : Matrix (X × A) (X × B) ℂ :=
  fun i j => if j.1 = p i.1 then f i.1 i.2 j.2 else 0

theorem rect_mul [Fintype X] [Fintype B] (p q : Equiv.Perm X)
    (f : X → Matrix A B ℂ) (g : X → Matrix B C ℂ) :
    rect p f * rect q g = rect (p.trans q) (fun x => f x * g (p x)) := by
  ext ⟨x,i⟩ ⟨y,j⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, rect, Equiv.trans_apply]
  rw [Finset.sum_eq_single (p x)]
  · by_cases h : y = q (p x) <;> simp [h]
  · intro z _ hz
    simp [hz]
  · simp

theorem rectH (f : X → Matrix A B ℂ) :
    (rect (Equiv.refl X) f)ᴴ = rect (Equiv.refl X) (fun x => (f x)ᴴ) := by
  ext ⟨x,i⟩ ⟨y,j⟩
  by_cases h : x = y <;> simp [rect, h, eq_comm]

def liftPair (s : X → Pair) : Matrix (Place X Dst) (Place X Src) ℂ :=
  rect (Equiv.refl X) fun x => (1 : SpinM) ⊗ₖ colourMap (s x)

theorem lift_sub (s t : X → Pair) : liftPair (s - t) = liftPair s - liftPair t := by
  ext i j
  by_cases h : j.1 = i.1 <;> simp [liftPair, rect, h, colour_sub, kroneckerMap_apply, mul_sub]

variable [Fintype X]

/-- Squaring the lifted matrix leaves only the scalar squared lengths at each site. -/
theorem lift_gram (s : X → Pair) :
    (liftPair s)ᴴ * liftPair s =
      blockShift (Equiv.refl X) (fun x => (sq (s x) : ℂ) • (1 : Fiber (Fin 4 × Src))) := by
  rw [liftPair, rectH, rect_mul]
  simp only [Equiv.refl_apply, kronH, conjTranspose_one, ← mul_kronecker_mul,
    Matrix.one_mul, colour_norm, kronecker_smul, one_kronecker_one]
  rfl

theorem lift_norm (s : X → Pair) {ε : ℝ} (hε : 0 ≤ ε) (hs : ∀ x, sq (s x) ≤ ε ^ 2) :
    ‖liftPair s‖ ≤ ε := by
  apply le_of_sq_le_sq _ hε
  rw [pow_two, ← l2_opNorm_conjTranspose_mul_self, lift_gram]
  apply blockShift_norm_le _ _ _ (sq_nonneg _)
  intro x
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg' _), norm_one, mul_one]
  exact hs x

omit [Fintype X] in
theorem square_rect (p : Equiv.Perm X) (f : X → Fiber A) : blockShift p f = rect p f := rfl

theorem spin (s : X → Pair) (a : SpinM) : onSpin a * liftPair s = liftPair s * onSpin a := by
  simp only [onSpin, square_rect, liftPair, rect_mul, Equiv.refl_apply, ← mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one]

theorem transport (S : Sites X) (U : Links X) (s : X → Pair) (μ : Fin 4) :
    hop S (target U) μ * liftPair s =
      liftPair (fun x => (fund U x μ).1 * s (S.step μ x)) * hop S (source U) μ := by
  have cov (x : X) (t : Pair) : (target U x μ).1 * colourMap t =
      colourMap ((fund U x μ).1 * t) * (source U x μ).1 := colour_cov (U (x, μ)) t
  simp only [hop, square_rect, liftPair, rect_mul, Equiv.refl_apply, ← mul_kronecker_mul, Matrix.one_mul, cov]
  rfl

/-- Factoring out the unitary source shift leaves the lifted edge difference. -/
theorem hop_error (S : Sites X) (U : Links X) (s : X → Pair) {ε : ℝ}
    (hε : 0 ≤ ε) (h : Parallel S U s ε) (μ : Fin 4) :
    ‖hop S (target U) μ * liftPair s - liftPair s * hop S (source U) μ‖ ≤ ε := by
  rw [transport, ← Matrix.sub_mul, ← lift_sub, 
    WilsonCompare.rect_unit (hop S (source U) μ) _ ((frame S (source U)).shiftL μ)]
  exact lift_norm _ hε (fun x => h.edge x μ)

end IndexFour.Inter

open IndexFour IndexFour.Inter XuGap.ActualU1BlockShiftU01
open scoped Matrix Matrix.L2OpNorm

/-- A unit pair gives a unitary intertwiner with error at most four edge errors. -/
theorem IndexFour.intertwiner : IndexFour.Intertwiner := by
  intro X _ _ S U s ε hε h
  have left : (liftPair s)ᴴ * liftPair s = 1 := by
    rw [lift_gram]
    simp only [h.unit, Complex.ofReal_one, one_smul]
    exact blockShift_one
  have e : Src ≃ Dst := Fintype.equivOfCardEq (by simp [Src, Dst])
  refine ⟨liftPair s, left, (Matrix.mul_eq_one_comm_of_equiv
    (Equiv.prodCongr (Equiv.refl X) (Equiv.prodCongr (Equiv.refl (Fin 4)) e))).mp left, ?_⟩
  refine (WilsonCompare.hamiltonian (W := frame S (source U)) (V := frame S (target U))
    (U := liftPair s) (fun i => spin s _) (spin s _)).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => ε) (fun i _ => hop_error S U s hε h i)).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num
  linarith

example : IndexFour.Intertwiner := IndexFour.intertwiner
#print axioms IndexFour.intertwiner
