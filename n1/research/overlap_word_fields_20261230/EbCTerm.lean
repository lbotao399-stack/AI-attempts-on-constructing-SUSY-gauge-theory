import EbCForm
import EbCHeat
import SlbGrowth

/-! From single-word diagonal moments to a weighted estimate on each
coefficient, including both heat difference factors. -/
noncomputable section
open Filter Topology Set
open scoped SchwartzMap ComplexConjugate NNReal InnerProductSpace
open GoT GoT.Theory FieldReconstruction InsertionEstimate ChiralValues WordEstimate OsReflection
open WordShift SlabTransfer
namespace SlabCoefficients
variable {T : Theory} {I : Type} {C : ℝ≥0 → I → I}
variable {B : T.U.BorelCalculus} {E : I → T.U.smooth} {G : I → I → ℂ}

theorem term_bound (g : ShiftedWords B C E) (k : Gram E G) {a : Term I}
    (r : Valid G a) (x y : I →₀ ℂ) :
    ‖form (value G C a) y x‖ ≤ cost a * size E x * size E y := by
  obtain ⟨c,l,u,d,b,o⟩ := r
  let P := side C a.widthL a.gap a.orderL y
  let Q := side C a.widthR a.gap a.orderR x
  have e : ‖q E (a.insert Q)‖ ≤ a.rate * size E Q :=
    SlabFields.estimate (gram k) c b o Q
  have i : ‖q E P‖ ≤ (a.widthL : ℝ)⁻¹ ^ a.orderL * size E y :=
    side_bound B C E g _ _ l d _ y
  have j := e.trans (mul_le_mul_of_nonneg_left (side_bound B C E g _ _ u d a.orderR x) c)
  rw [term_form,norm_mul,← gram k]
  refine (mul_le_mul_of_nonneg_left ((norm_inner_le_norm (q E P) (q E (a.insert Q))).trans
    (mul_le_mul i j (norm_nonneg _) ((norm_nonneg _).trans i))) (norm_nonneg a.coeff)).trans_eq ?_
  unfold cost
  ring

theorem packet_bound (g : ShiftedWords B C E) (k : Gram E G) {m : ℕ} (a : Fin m → Term I)
    (v : ∀ i, Valid G (a i)) {D : ℝ} (d : ∑ i, cost (a i) ≤ D) (x y : I →₀ ℂ) :
    ‖∑ i, form (value G C (a i)) y x‖ ≤ D * size E x * size E y := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
    (fun i _ => term_bound g k (v i) x y)).trans ?_)
  rw [← Finset.sum_mul,← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right d
    (norm_nonneg _)) (norm_nonneg _)

#print axioms SlabCoefficients.term_bound
#print axioms SlabCoefficients.packet_bound
end SlabCoefficients
