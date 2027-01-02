import WickJets.Variation

/-! The product rule keeps the value budget of every original incoming coefficient, including repetitions and the order zero scalar. -/
namespace XuGap.WickJets
noncomputable section
open scoped BigOperators

open SignedRows RetainedPaths GroupedPaths
variable {Ω X I Y : Type} {N n k : ℕ} {α s q h : ℝ}
open scoped ContDiff
variable [MeasurableSpace Ω] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E} {K : ℕ} {D : ℝ}

structure Coefficients (c : Ω → I → ℂ) (K : ℕ) (u : E) (D : ℝ) (w : I → ℝ) where
  value : Ω → I → E → ℂ
  original : ∀ z i, value z i u = c z i
  measured : ∀ i a, Measurable (fun z => value z i a)
  bound : ∀ z i a, priced K a D (w i) (value z i)

theorem priced.prod (f : Fin n → E → ℂ) (w : Fin n → ℝ) (x : E)
    (h : ∀ i, priced K x D (w i) (f i)) :
    priced K x (n*D) (∏ i, w i) (fun z => ∏ i, f i z) := by
  induction n with
  | zero =>
    simpa only [Finset.univ_eq_empty,Finset.prod_empty,norm_one,Nat.cast_zero,zero_mul]
      using constant K x (1:ℂ)
  | succ n ih =>
    have e := (h 0).mul (ih (fun i => f i.succ) (fun i => w i.succ) (fun i => h i.succ))
    simp only [Fin.prod_univ_succ,Nat.cast_succ,add_mul,one_mul]
    rw [add_comm]
    exact e

variable {c : Ω → I → ℂ} {w : I → ℝ} (F : Coefficients c K u D w)
theorem Coefficients.product (t : Fin n → I) (z : Ω) (a : E) :
    priced K a (n*D) (∏ i, w (t i)) (fun b => ∏ i, F.value z (t i) b) :=
  priced.prod _ _ _ fun i => F.bound z (t i) a

end
end XuGap.WickJets
#print axioms XuGap.WickJets.Coefficients
#print axioms XuGap.WickJets.priced.prod
#print axioms XuGap.WickJets.Coefficients.product
