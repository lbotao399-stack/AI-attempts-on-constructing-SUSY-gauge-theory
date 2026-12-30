import GoT.Stmt.OppositeCurl
import GoT.Stmt.AdjointAlgebra
import WardLib.LabelBasics
import WardDag.SpinTwoTable
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology MeasureTheory
namespace GoT.WardProof.SpinTwoTable
open GoT WardLib
variable {T : Theory}

def lowr (a c : ℂ) (ha : a ≠ 0) : SL2 := ⟨!![a, 0; c, a⁻¹], by simp [Matrix.det_fin_two, ha]⟩
def upr (a c : ℂ) (hc : c ≠ 0) : SL2 := ⟨!![a, -c⁻¹; c, 0], by simp [Matrix.det_fin_two, hc]⟩
def dia (z : ℂ) (hz : z ≠ 0) : SL2 := ⟨!![z, 0; 0, z⁻¹], by simp [Matrix.det_fin_two, hz]⟩
def uni1 (t : ℂ) : SL2 := ⟨!![1, t; 0, 1], by simp [Matrix.det_fin_two]⟩

theorem v3 : ((3 : Fin 5) : ℕ) = 3 := rfl
theorem v4 : ((4 : Fin 5) : ℕ) = 4 := rfl
theorem alg (a b q0 q1 q2 q3 q4 : ℂ) (h : a ≠ 0) :
    a ^ 4 * (q0 + q1 * (b * a⁻¹) + q2 * (b * a⁻¹) ^ 2 + q3 * (b * a⁻¹) ^ 3 + q4 * (b * a⁻¹) ^ 4) =
      q0 * a ^ 4 + q1 * a ^ 3 * b + q2 * a ^ 2 * b ^ 2 + q3 * a * b ^ 3 + q4 * b ^ 4 := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c * a := ⟨b * a⁻¹, by rw [mul_assoc, inv_mul_cancel₀ h, mul_one]⟩
  rw [mul_assoc, mul_inv_cancel₀ h]; ring

open Polynomial in
theorem aevev (P : MvPolynomial (Bool × Fin 2 × Fin 2) ℂ) (g : Bool × Fin 2 × Fin 2 → ℂ[X]) (x : ℂ) :
    (MvPolynomial.aeval g P).eval x = P.eval fun i => (g i).eval x := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, eval_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, eval_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, hp]

open Polynomial in
/-- a function of the first column, homogeneous of degree 4 and regular, is a binary quartic -/
theorem quartic (f : SL2 → ℂ) (P : MvPolynomial (Bool × Fin 2 × Fin 2) ℂ)
    (hP : ∀ A : SL2, f A = P.eval fun i => if i.1 then A.1 i.2.1 i.2.2 else (1 : SL2).1 i.2.1 i.2.2)
    (hN : ∀ A t, f (A * uni1 t) = f A) (hT : ∀ A z hz, f (A * dia z hz) = z ^ 4 * f A) :
    ∃ q : Fin 5 → ℂ, ∀ A : SL2, f A = ∑ i, mono 4 ![A.1 0 0, A.1 1 0] i * q i := by
  -- only the first column matters
  have col (A B : SL2) (h0 : A.1 0 0 = B.1 0 0) (h1 : A.1 1 0 = B.1 1 0) : f A = f B := by
    have dA := A.2
    have dB := B.2
    rw [Matrix.det_fin_two] at dA dB
    have : B = A * uni1 (A.1 1 1 * B.1 0 1 - A.1 0 1 * B.1 1 1) := by
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp [uni1, Matrix.mul_apply, Fin.sum_univ_two, h0, h1]
      · rw [h0, h1] at dA; linear_combination (-B.1 0 1) * dA + (A.1 0 1) * dB
      · rw [h0, h1] at dA; linear_combination (-B.1 1 1) * dA + (A.1 1 1) * dB
    rw [this, hN]
  -- along `(1, x)` and `(x, 1)` the function is a polynomial
  let q : ℂ[X] := MvPolynomial.aeval (fun i : Bool × Fin 2 × Fin 2 =>
    if i.1 then (!![1, 0; X, 1] : Matrix (Fin 2) (Fin 2) ℂ[X]) i.2.1 i.2.2
      else (1 : Matrix (Fin 2) (Fin 2) ℂ[X]) i.2.1 i.2.2) P
  let r : ℂ[X] := MvPolynomial.aeval (fun i : Bool × Fin 2 × Fin 2 =>
    if i.1 then (!![X, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ[X]) i.2.1 i.2.2
      else (1 : Matrix (Fin 2) (Fin 2) ℂ[X]) i.2.1 i.2.2) P
  have ev (g : Bool × Fin 2 × Fin 2 → ℂ[X]) (x : ℂ) :
      (MvPolynomial.aeval g P).eval x = P.eval fun i => (g i).eval x := by
    exact aevev P g x
  have hq (x : ℂ) : q.eval x = f (lowr 1 x one_ne_zero) := by
    rw [hP, ev]; refine congrArg (fun g => MvPolynomial.eval g P) (funext ?_); rintro ⟨a, i, j⟩
    cases a <;> fin_cases i <;> fin_cases j <;> simp [lowr]
  have hr (x : ℂ) : r.eval x = f (upr x 1 one_ne_zero) := by
    rw [hP, ev]; refine congrArg (fun g => MvPolynomial.eval g P) (funext ?_); rintro ⟨a, i, j⟩
    cases a <;> fin_cases i <;> fin_cases j <;> simp [upr]
  have a0 (A : SL2) (h : A.1 0 0 ≠ 0) : f A = A.1 0 0 ^ 4 * q.eval (A.1 1 0 / A.1 0 0) := by
    rw [hq, ← hT _ _ h]
    exact col _ _ (by simp [lowr, dia]) (by simp [lowr, dia]; field_simp)
  have c0 (A : SL2) (h : A.1 1 0 ≠ 0) : f A = A.1 1 0 ^ 4 * r.eval (A.1 0 0 / A.1 1 0) := by
    rw [hr, ← hT _ _ h]
    exact col _ _ (by simp [upr, dia]; field_simp) (by simp [upr, dia])
  have rel (x : ℂ) (hx : x ≠ 0) : q.eval x = x ^ 4 * r.eval x⁻¹ := by
    have a := a0 (lowr 1 x one_ne_zero) (by simp [lowr])
    have c := c0 (lowr 1 x one_ne_zero) (by simpa [lowr] using hx)
    rw [a] at c
    simpa [lowr] using c
  -- the degree of `q` is at most four
  have id : X ^ r.natDegree * q = X ^ 4 * r.reverse := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine Set.Infinite.mono (s := {0}ᶜ) ?_ (Set.Finite.infinite_compl (Set.finite_singleton _))
    intro x hx
    have hx : x ≠ 0 := hx
    letI := invertibleOfNonzero (inv_ne_zero hx)
    have k := Polynomial.eval₂_reverse_mul_pow (RingHom.id ℂ) x⁻¹ r
    change r.reverse.eval (⅟x⁻¹) * _ = r.eval x⁻¹ at k
    rw [invOf_eq_inv, inv_inv] at k
    simp only [Set.mem_setOf_eq, eval_mul, eval_pow, eval_X, rel x hx, ← k]
    have : x ^ r.natDegree * x⁻¹ ^ r.natDegree = 1 := by rw [← mul_pow, mul_inv_cancel₀ hx, one_pow]
    linear_combination (x ^ 4 * eval x r.reverse) * this
  have dq : q.natDegree ≤ 4 := by
    by_cases q0 : q = 0
    · simp [q0]
    have r0 : r.reverse ≠ 0 := by
      intro z; rw [z, mul_zero] at id
      exact (mul_ne_zero (pow_ne_zero _ X_ne_zero) q0) id
    have := congrArg natDegree id
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) q0, natDegree_mul (pow_ne_zero _ X_ne_zero) r0,
      natDegree_X_pow, natDegree_X_pow] at this
    have := r.reverse_natDegree_le
    omega
  have qe (x : ℂ) : q.eval x = ∑ i : Fin 5, q.coeff i * x ^ i.val := by
    rw [Polynomial.eval_eq_sum_range' (n := 5) (by omega), Finset.sum_range]
  -- `r` is the reversed polynomial
  have re : r = ∑ i : Fin 5, C (q.coeff i) * X ^ (4 - i.val) := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine Set.Infinite.mono (s := {0}ᶜ) ?_ (Set.Finite.infinite_compl (Set.finite_singleton _))
    intro x hx
    have hx : x ≠ 0 := hx
    have k := rel x⁻¹ (inv_ne_zero hx)
    rw [inv_inv, qe] at k
    have : r.eval x = x ^ 4 * ∑ i : Fin 5, q.coeff i * x⁻¹ ^ i.val := by rw [k]; field_simp
    simp only [Set.mem_setOf_eq, this, Fin.sum_univ_five, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    simp [v3, v4]
    linear_combination alg x 1 (q.coeff 0) (q.coeff 1) (q.coeff 2) (q.coeff 3) (q.coeff 4) hx
  refine ⟨fun i => q.coeff i, fun A => ?_⟩
  by_cases h : A.1 0 0 = 0
  · have h1 : A.1 1 0 ≠ 0 := fun z => by
      have := A.2; rw [Matrix.det_fin_two, h, z] at this; simp at this
    rw [c0 A h1, h, re]
    simp [mono, Fin.sum_univ_five, v3, v4]
  · rw [a0 A h, qe]
    simp [mono, Fin.sum_univ_five, v3, v4]
    linear_combination alg (A.1 0 0) (A.1 1 0) (q.coeff 0) (q.coeff 1) (q.coeff 2) (q.coeff 3) (q.coeff 4) h

theorem table (h : Core T) {w : T.L} (hw : w ∈ T.dim 8) (hu : T.HighU 4 w) (hd : ∀ B, T.rot (1, B) w = w) :
    ∃ τ : (Fin 5 → ℂ) →ₗ[ℂ] T.L, (∀ x, τ x ∈ T.dim 8) ∧
      (∀ (A B : SL2) d, T.rot (A, B) (τ (mono 4 d)) = τ (mono 4 (A.1 *ᵥ d))) ∧ τ (mono 4 ![1, 0]) = w := by
  haveI := h.dim_finite 8
  let b := Module.finBasis ℂ (T.dim 8)
  choose c hc using fun i => LinearMap.exists_extend (b.coord i)
  have hc' (i) (x : T.dim 8) : c i x = b.repr x i := by
    rw [← Basis.coord_apply, ← hc i]; rfl
  have q (i) : ∃ q : Fin 5 → ℂ, ∀ A : SL2, c i (T.rot (A, 1) w) = ∑ j, mono 4 ![A.1 0 0, A.1 1 0] j * q j := by
    obtain ⟨P, hP⟩ := h.rot_poly w (c i)
    have m (A B : SL2) : T.rot (A * B, 1) w = T.rot (A, 1) (T.rot (B, 1) w) := by
      rw [← Module.End.mul_apply, ← map_mul]; simp
    refine quartic _ P (fun A => hP A 1) (fun A t => ?_) fun A z hz => ?_
    · rw [m, hu.2 t _ rfl]
    · rw [m, hu.1 z _ rfl, map_smul, map_smul, smul_eq_mul]
  choose q hq using q
  let v (j : Fin 5) : T.L := ∑ i, q i j • (b i : T.L)
  let τ : (Fin 5 → ℂ) →ₗ[ℂ] T.L := ∑ j, (LinearMap.proj j : (Fin 5 → ℂ) →ₗ[ℂ] ℂ).smulRight (v j)
  have τe (x) : τ x = ∑ j, x j • v j := by simp [τ]
  have orb (A : SL2) : T.rot (A, 1) w = τ (mono 4 ![A.1 0 0, A.1 1 0]) := by
    have k := b.sum_repr ⟨T.rot (A, 1) w, h.rot_dim _ _ _ hw⟩
    have k' := congrArg (fun x : T.dim 8 => (x : T.L)) k
    simp only [Submodule.coe_sum, Submodule.coe_smul, ← hc', hq] at k'
    rw [← k', τe]
    simp only [v, Finset.smul_sum, Finset.sum_smul, smul_smul]
    rw [Finset.sum_comm]
  refine ⟨τ, fun x => ?_, fun A B d => ?_, ?_⟩
  · rw [τe]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ <| Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (b i).2
  · by_cases d0 : d = 0
    · subst d0
      have : mono 4 0 = 0 := by ext i; fin_cases i <;> simp [mono]
      rw [Matrix.mulVec_zero, this, map_zero, map_zero]
    obtain ⟨D, h0, h1⟩ : ∃ D : SL2, D.1 0 0 = d 0 ∧ D.1 1 0 = d 1 := by
      by_cases k : d 0 = 0
      · have : d 1 ≠ 0 := fun z => d0 (by ext i; fin_cases i <;> simp [k, z])
        exact ⟨upr (d 0) (d 1) this, by simp [upr], by simp [upr]⟩
      · exact ⟨lowr (d 0) (d 1) k, by simp [lowr], by simp [lowr]⟩
    have e1 : d = ![D.1 0 0, D.1 1 0] := by ext i; fin_cases i <;> simp [h0, h1]
    have e2 : A.1 *ᵥ d = ![(A * D).1 0 0, (A * D).1 1 0] := by
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, h0, h1]
    rw [e2, ← orb, e1, ← orb, ← Module.End.mul_apply, ← map_mul]
    have : ((A, B) * (D, 1) : SL2 × SL2) = (A * D, 1) * (1, B) := by simp
    rw [this, map_mul, Module.End.mul_apply, hd]
  · have := orb 1
    rw [show ((1, 1) : SL2 × SL2) = 1 from rfl, map_one] at this
    simpa using this.symm

end GoT.WardProof.SpinTwoTable

namespace GoT
open WardLib WardProof.SpinTwoTable in
theorem WardProof.SpinTwoTable (OC : Stmt.OppositeCurl) (AA : Stmt.AdjointAlgebra) : Ward.SpinTwoTable := fun T h => by
  obtain ⟨inv, -, -, sδ, sr⟩ := AA T h
  obtain ⟨⟨c, c0, hc⟩, -⟩ := OC T h
  obtain ⟨B, hB, lB, uB, eB⟩ := h.curl_exact
  let br (A : SL2) : SL2 := Matrix.SpecialLinearGroup.map (starRingEnd ℂ) A
  have b1 (A) : (br A).1 = A.1.map conj := rfl
  have b2 (A) : A.1 = (br A).1.map conj := by rw [b1]; ext i j; simp
  have o1 : (1 : SL2).1 = (1 : SL2).1.map conj := by ext i j; fin_cases i <;> fin_cases j <;> simp
  have pB : T.par B = B := by
    have : ((-1, -1) : SL2 × SL2) = (1, -1) * (-1, 1) := by simp
    rw [Theory.par, this, map_mul, Module.End.mul_apply, lB.1, lB.2 (-1) (-1) (by
      ext i j; fin_cases i <;> fin_cases j <;> simp [inv_neg])]
    norm_num
  have eW : T.curlOpp = T.δ 0 (c⁻¹ • T.star B) := by
    have := (sδ 0 B).2
    rw [pB, ← eB, hc] at this
    rw [map_smul, ← this, smul_smul, inv_mul_cancel₀ c0, one_smul]
  have hu : T.HighU 4 (c⁻¹ • T.star B) := by
    refine ⟨fun z A hA => ?_, fun t A hA => ?_⟩
    · have k := sr 1 (br A) 1 A B o1 (b2 A)
      rw [lB.2 (conj z) (br A) (by rw [b1, hA]; ext i j; fin_cases i <;> fin_cases j <;> simp),
        LinearMap.map_smulₛₗ, map_pow, conj_conj] at k
      rw [map_smul, ← k, smul_comm]
    · have k := sr 1 (br A) 1 A B o1 (b2 A)
      rw [uB (conj t) (br A) (by rw [b1, hA]; ext i j; fin_cases i <;> fin_cases j <;> simp)] at k
      rw [map_smul, ← k]
  have hd (D) : T.rot (1, D) (c⁻¹ • T.star B) = c⁻¹ • T.star B := by
    have k := sr (br D) 1 D 1 B (b2 D) o1
    rw [lB.1] at k
    rw [map_smul, ← k]
  obtain ⟨τ, t1, t2, t3⟩ := table h (Submodule.smul_mem _ _ (h.star_dim _ _ hB)) hu hd
  exact ⟨τ, t1, t2, t3 ▸ hu, t3 ▸ eW⟩
end GoT
