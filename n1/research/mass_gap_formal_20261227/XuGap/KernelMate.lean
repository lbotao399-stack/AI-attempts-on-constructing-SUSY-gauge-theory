import XuGap.SiteSaturation

/-!
# The quaternionic partner on a marked colour line
-/

noncomputable section
open Matrix
open scoped Kronecker ComplexConjugate
namespace XuGap

variable {n : ℕ} [NeZero n] {D : CBlock (FullSlot n)}

def kernelMate (v : FullSlot n → ℂ) := spinReal n *ᵥ fun i => conj (v i)

theorem chargedOverlap.mate_zero (h : chargedOverlap D)
    {v : FullSlot n → ℂ} (hv : D *ᵥ v = 0) : D *ᵥ kernelMate v = 0 := by
  have hb : barBlock D *ᵥ (fun i => conj (v i)) = 0 := by
    funext i
    have he := congrArg (fun z => conj z) (congrFun hv i)
    simpa [barBlock, mulVec, dotProduct] using he
  have hr := h.reality
  rw [kernelMate, mulVec_mulVec, hr, ← mulVec_mulVec, hb, mulVec_zero]

def pairRead (p : MajoranaPairs n) (v : FullSlot n → ℂ) (i : Fin 2) :=
  v (pairOrder n (p,i))

theorem mate_line (p : MajoranaPairs n) (v : FullSlot n → ℂ) :
    pairRead p (kernelMate v) 0 = conj (pairRead p v 1) ∧
      pairRead p (kernelMate v) 1 = -conj (pairRead p v 0) := by
  rcases p with ⟨⟨x,h⟩,a⟩
  simp only [pairRead, pairOrder, Equiv.coe_fn_mk, kernelMate, spinReal, liftSpin, boxJ,
    mulVec, dotProduct, Fintype.sum_prod_type, kronecker_apply, Matrix.one_apply, Prod.mk.injEq,
    ite_mul, mul_ite, mul_zero, zero_mul, mul_one, one_mul, ite_and, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  simp [Fin.sum_univ_two, skewTwo]

theorem line_pivot {p : MajoranaPairs n} {v : FullSlot n → ℂ} (hv : pairRead p v ≠ 0) :
    pairRead p v 0 * pairRead p (kernelMate v) 1 -
    pairRead p v 1 * pairRead p (kernelMate v) 0 ≠ 0 := by
  obtain ⟨h₀,h₁⟩ := mate_line p v
  intro he
  rw [h₁, h₀, mul_neg, Complex.mul_conj, Complex.mul_conj, ← neg_add', neg_eq_zero,
    ← Complex.ofReal_add, Complex.ofReal_eq_zero] at he
  have ha := (add_eq_zero_iff_of_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)).mp he
  rw [Complex.normSq_eq_zero, Complex.normSq_eq_zero] at ha
  apply hv
  funext i
  fin_cases i
  · exact ha.1
  · exact ha.2

theorem line_interpolate {p : MajoranaPairs n} {v : FullSlot n → ℂ}
    (hv : pairRead p v ≠ 0) (w : Fin 2 → ℂ) :
    ∃ a b : ℂ, pairRead p (a • v + b • kernelMate v) = w := by
  let u := pairRead p v
  let z := pairRead p (kernelMate v)
  let d := u 0 * z 1 - u 1 * z 0
  have hd : d ≠ 0 := line_pivot hv
  refine ⟨(w 0 * z 1 - w 1 * z 0)/d, (u 0 * w 1 - u 1 * w 0)/d, ?_⟩
  funext i
  change (w 0 * z 1 - w 1 * z 0)/d * u i + (u 0 * w 1 - u 1 * w 0)/d * z i = w i
  field_simp
  unfold d
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> ring

end XuGap

#print axioms XuGap.chargedOverlap.mate_zero
#print axioms XuGap.mate_line
#print axioms XuGap.line_pivot
#print axioms XuGap.line_interpolate
