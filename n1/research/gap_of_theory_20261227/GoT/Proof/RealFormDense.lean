import GoT.Compat
import GoT.Stmt.RealFormDense

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology

namespace GoT

namespace RealFormDense

/-- `U(x) L(y) U(z) L(w)`, a product of four elementary matrices. -/
def elem (v : Fin 4 → ℂ) : SL2 :=
  ⟨!![(1 + v 0 * v 1) * (1 + v 2 * v 3) + v 0 * v 3, (1 + v 0 * v 1) * v 2 + v 0;
      v 1 * (1 + v 2 * v 3) + v 3, v 1 * v 2 + 1], by rw [Matrix.det_fin_two]; simp; ring⟩

/-- Every unimodular matrix is a product of four elementary matrices. -/
theorem elem_surj (A : SL2) : ∃ v, elem v = A := by
  have dt := A.2
  rw [Matrix.det_fin_two] at dt
  by_cases d : A.1 1 1 = 0
  · have c : A.1 1 0 ≠ 0 := fun c => by simp [c, d] at dt
    refine ⟨![(A.1 0 0 - 1) / A.1 1 0, A.1 1 0, A.1 0 1, 0], ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [elem]
    · field_simp
    · field_simp; linear_combination (1 - A.1 0 0) * dt + (A.1 0 0 * (A.1 0 0 - 1)) * d
    · linear_combination -dt + (A.1 0 0 - 1) * d
  · refine ⟨![(A.1 0 1 - 1) / A.1 1 1, A.1 1 1 - 1, 1, (A.1 1 0 - A.1 1 1 + 1) / A.1 1 1], ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [elem]
    · field_simp; linear_combination -A.1 1 1 * dt
    · field_simp; ring
    · field_simp; ring

/-- The entries of `elem` as polynomials. -/
def elemP {σ : Type} (v : Fin 4 → MvPolynomial σ ℂ) : Matrix (Fin 2) (Fin 2) (MvPolynomial σ ℂ) :=
  !![(1 + v 0 * v 1) * (1 + v 2 * v 3) + v 0 * v 3, (1 + v 0 * v 1) * v 2 + v 0;
      v 1 * (1 + v 2 * v 3) + v 3, v 1 * v 2 + 1]

theorem eval_elemP {σ : Type} (v : Fin 4 → MvPolynomial σ ℂ) (s : σ → ℂ) (i j) :
    (elemP v i j).eval s = (elem fun k => (v k).eval s).1 i j := by
  fin_cases i <;> fin_cases j <;> simp [elemP, elem]

/-- Holomorphic and antiholomorphic coordinates `x ± i y`. -/
def crd (c : ℂ) (k : Fin 4) : MvPolynomial (Bool × Fin 4) ℂ :=
  .X (true, k) + .C c * .X (false, k)

/-- The pullback of `p` to the coordinates. -/
def pull (p : MvPolynomial (Bool × Fin 2 × Fin 2) ℂ) : MvPolynomial (Bool × Fin 4) ℂ :=
  p.bind₁ fun i => if i.1 then elemP (crd I) i.2.1 i.2.2 else elemP (crd (-I)) i.2.1 i.2.2

theorem eval_pull (p) (s : Bool × Fin 4 → ℂ) : (pull p).eval s =
    p.eval (entries (elem fun k => s (true, k) + I * s (false, k))
      (elem fun k => s (true, k) + -I * s (false, k))) := by
  rw [pull, ← MvPolynomial.coe_aeval_eq_eval, RingHom.coe_coe, MvPolynomial.aeval_bind₁,
    ← MvPolynomial.coe_aeval_eq_eval, RingHom.coe_coe]
  congr 2
  funext i
  rw [entries]
  split_ifs <;> simp [MvPolynomial.aeval_eq_eval, eval_elemP, crd]

theorem elem_conj (v : Fin 4 → ℂ) : (elem fun k => conj (v k)).1 = (elem v).1.map conj := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [elem]

end RealFormDense

open RealFormDense in
theorem Proof.RealFormDense : Stmt.RealFormDense := by
  intro p h A B
  have z : pull p = 0 := by
    refine MvPolynomial.funext_set (fun _ => Set.range ((↑) : ℝ → ℂ))
      (fun _ => Set.infinite_range_of_injective ofReal_injective) fun s hs => ?_
    rw [eval_pull, map_zero]
    refine h _ _ ?_
    rw [← elem_conj]
    congr 2
    funext k
    obtain ⟨a, ha⟩ := hs (true, k) (Set.mem_univ _)
    obtain ⟨b, hb⟩ := hs (false, k) (Set.mem_univ _)
    simp [← ha, ← hb]
  obtain ⟨a, rfl⟩ := elem_surj A
  obtain ⟨b, rfl⟩ := elem_surj B
  have e := eval_pull p fun i => if i.1 then (a i.2 + b i.2) / 2 else (a i.2 - b i.2) / (2 * I)
  rw [z, map_zero] at e
  rw [e]
  have ea : (fun k => (a k + b k) / 2 + I * ((a k - b k) / (2 * I))) = a := by
    funext k; field_simp; ring
  have eb : (fun k => (a k + b k) / 2 + -I * ((a k - b k) / (2 * I))) = b := by
    funext k; field_simp; ring
  simp only [if_true, Bool.false_eq_true, if_false, ea, eb]

end GoT
