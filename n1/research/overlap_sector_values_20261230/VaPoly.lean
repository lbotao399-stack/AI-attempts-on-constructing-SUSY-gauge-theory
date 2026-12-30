import VcEnd
import GoT.Proof.RealFormDense

/-!
# A bounded complex polynomial on real coordinate space is constant
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace SectorValue
variable {T : Theory}

theorem bounded_real (p : Polynomial ℝ) {C : ℝ} (b : ∀ t : ℝ, |p.eval t| ≤ C) :
    p.eval 1 = p.eval 0 := by
  have d : p.degree ≤ 0 := by
    by_contra! h
    obtain ⟨t,k⟩ := ((p.abs_tendsto_atTop h).eventually (eventually_gt_atTop C)).exists
    exact (not_lt_of_ge (b t)) k
  rw [Polynomial.eq_C_of_degree_le_zero d,Polynomial.eval_C,Polynomial.eval_C]

theorem real_line {σ : Type} (p : MvPolynomial σ ℂ) (v : σ → ℝ) :
    ∃ u w : Polynomial ℝ, ∀ t : ℝ,
      (p.eval (fun i => ((t*v i : ℝ) : ℂ))).re = u.eval t ∧
      (p.eval (fun i => ((t*v i : ℝ) : ℂ))).im = w.eval t := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨Polynomial.C a.re,Polynomial.C a.im,by simp⟩
  | add p q hp hq =>
    obtain ⟨u,w,h⟩ := hp
    obtain ⟨u',w',k⟩ := hq
    exact ⟨u+u',w+w',fun t => by simp only [map_add,Polynomial.eval_add,Complex.add_re,Complex.add_im,(h t).1,(h t).2,(k t).1,(k t).2,true_and]⟩
  | mul_X p i hp =>
    obtain ⟨u,w,h⟩ := hp
    refine ⟨u*(Polynomial.X * Polynomial.C (v i)),w*(Polynomial.X * Polynomial.C (v i)),fun t => ?_⟩
    simp only [map_mul,MvPolynomial.eval_X,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,zero_add,add_zero,
      Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,(h t).1,(h t).2,true_and]

theorem bounded_pull {σ : Type} (p : MvPolynomial σ ℂ) {C : ℝ}
    (h : ∀ v : σ → ℝ, ‖p.eval (fun i => (v i : ℂ))‖ ≤ C) :
    p = MvPolynomial.C (p.eval 0) := by
  refine GoT.MvPolynomial.funext_set (fun _ => Set.range ((↑) : ℝ → ℂ))
    (fun _ => Set.infinite_range_of_injective Complex.ofReal_injective) ?_
  intro x hx
  choose v d using fun i => hx i (Set.mem_univ _)
  obtain ⟨u,w,k⟩ := real_line p v
  have a := bounded_real u (C := C) (fun t => by
    rw [← (k t).1]
    exact (Complex.abs_re_le_norm _).trans (h (fun i => t*v i)))
  have b := bounded_real w (C := C) (fun t => by
    rw [← (k t).2]
    exact (Complex.abs_im_le_norm _).trans (h (fun i => t*v i)))
  rw [← (k 1).1,← (k 0).1] at a
  rw [← (k 1).2,← (k 0).2] at b
  have z : (fun _ : σ => (0 : ℂ)) = 0 := rfl
  simpa only [one_mul,zero_mul,Complex.ofReal_zero,z,d,MvPolynomial.eval_C] using
    (Complex.ext a b)

#print axioms SectorValue.bounded_real
#print axioms SectorValue.real_line
#print axioms SectorValue.bounded_pull
end SectorValue
