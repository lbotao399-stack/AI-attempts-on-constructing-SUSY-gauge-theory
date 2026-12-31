import WardDag.AngularFrame
import WardLib.PolyFin
import WardLib.SheetRay
import WardLib.SheetSpace

noncomputable section

open scoped ComplexConjugate InnerProductSpace

open Complex Matrix Filter Topology

/-! The fields of the primitive `M` on tensors, their parity and their weight under the boost (T10, `stabilizer`). -/

namespace GoT.WardLib.SheetFrame

open Tens GoT Ward Theory SheetSpace SheetRay

theorem sq_cx {w : E4} (h : ‖w‖ = 1) : ∑ μ, cx w μ ^ 2 = 1 := by
  have := congrArg (fun x : ℝ => (x : ℂ)) (WardProof.Pole.sq_sum h)
  push_cast at this
  simpa [Fin.sum_univ_four, cx] using this

/-- The boost acts on complex vectors by the complex rotation `K (t I)`. -/
theorem boost_vec (t : ℝ) (w : Fin 4 → ℂ) : eucC (K (t * I) *ᵥ w) = (bb t).1.1 * eucC w * (bb t).2.1ᵀ := by
  have p : cexp (t / 2) * cexp (t / 2) = cexp t := by rw [← Complex.exp_add]; congr 1; ring
  have q : cexp (-t / 2) * cexp (-t / 2) = cexp (-t) := by rw [← Complex.exp_add]; congr 1; ring
  have r : cexp (t / 2) * cexp (-t / 2) = 1 := by
    rw [← Complex.exp_add, show (t / 2 + -t / 2 : ℂ) = 0 by ring, Complex.exp_zero]
  rw [WardProof.Pairs.eucC_val, WardProof.Pairs.eucC_val]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [K, bb, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_four,
      Complex.cos_mul_I, Complex.sin_mul_I]
  · linear_combination (-(w 0 - I * w 3)) * p + (w 0 - I * w 3) * Complex.cosh_add_sinh t - Complex.sinh t * w 0 * I_sq
  · linear_combination (I * w 1 + w 2) * r
  · linear_combination (I * w 1 - w 2) * r
  · linear_combination (-(w 0 + I * w 3)) * q + (w 0 + I * w 3) * Complex.cosh_sub_sinh t + Complex.sinh t * w 0 * I_sq

theorem frame {T : Theory} (AF : Ward.AngularFrame) (hT : Core T) {n m : ℕ} (S : T.ShortDistance n m) (hn : 8 ≤ n)
    (hm : 8 ≤ m) (b) (hb : T.IsPrimitive b) : ∃ (N : ℕ) (a : Fin N → ℝ → ℂ), ∀ᶠ D in atTop, ∃ Φ : Fin N → E D →ₗ[ℂ] T.L,
    (∀ s, 0 < s → s ≤ S.r₀ (1 / 2) → ∀ w η : E4, ‖w‖ = 1 →
      T.bi (fun μ => Theory.zD S b μ s w η) 1 1 = ∑ k, a k s • Φ k (e2 D w η)) ∧
    (∀ k, ∀ x ∈ B D, T.par (Φ k x) = Φ k x) ∧
    ∀ k (t : ℝ), ∀ x ∈ B D, T.rot (bb t) (Φ k x) = (Real.exp (t * 2) : ℂ) • Φ k (act D (K (t * I)) x) := by
  obtain ⟨N, a, F, pol, dec, cov⟩ := AF T hT n m S hn hm b hb
  refine ⟨N, a, ?_⟩
  filter_upwards [eventually_all.mpr fun k => factor (fun w η => F k w η 1 1) (pol k 1 1)] with D hD
  choose Φ hΦ using hD
  refine ⟨Φ, fun s s0 s1 w η hw => ?_, fun k x hx => ?_, fun k t x hx => ?_⟩
  · rw [dec s s0 s1 w η hw]
    exact Finset.sum_congr rfl fun k _ => by rw [e2, hΦ]; rfl
  · have : B D ≤ LinearMap.eqLocus (T.par ∘ₗ Φ k) (Φ k) := Submodule.span_le.mpr (by
      rintro _ ⟨w, η, nw, -, -, rfl⟩
      change T.par (Φ k (e2 D w η)) = Φ k (e2 D w η)
      have i : ((-1 : SL2)⁻¹).1 = -1 := by rw [inv_neg, inv_one]; rfl
      have v : ((-1 : SL2)).1 = -1 := rfl
      have c := cov k (-1) (-1) (-1) (by rw [v]; ext i j; fin_cases i <;> fin_cases j <;> simp) (cx w) (cx η) (cx w) (cx η)
        (sq_cx nw) (by rw [v]; simp) (by rw [v]; simp) 1 1
      rw [e2, hΦ]
      refine c.trans ?_
      rw [i]
      simp [Fin.sum_univ_two])
    exact this hx
  · have : B D ≤ LinearMap.eqLocus (T.rot (bb t) ∘ₗ Φ k) ((Real.exp (t * 2) : ℂ) • (Φ k ∘ₗ act D (K (t * I)))) :=
      Submodule.span_le.mpr (by
        rintro _ ⟨w, η, nw, -, -, rfl⟩
        change T.rot (bb t) (Φ k (e2 D w η)) = (Real.exp (t * 2) : ℂ) • Φ k (act D (K (t * I)) (e2 D w η))
        have h1 : (bb t).1.1 = !![(Real.exp (t / 2) : ℂ), 0; 0, (Real.exp (t / 2) : ℂ)⁻¹] := by
          simp [bb, neg_div, Complex.exp_neg]
        have h2 : ((bb t).1⁻¹).1 = !![(Real.exp (t / 2) : ℂ)⁻¹, 0; 0, (Real.exp (t / 2) : ℂ)] := by
          rw [Matrix.SpecialLinearGroup.coe_inv, h1, Matrix.adjugate_fin_two_of]; simp
        have c := cov k (Real.exp (t / 2)) (bb t).1 (bb t).2 h1 (cx w) (cx η) _ _ (sq_cx nw) (boost_vec t _)
          (boost_vec t _) 1 1
        rw [e2, act_ten, hΦ, hΦ]
        refine c.trans ?_
        rw [show (bb t).2 = (bb t).1 from rfl, h2, Fin.sum_univ_two]
        have p : (Real.exp (t / 2) : ℂ) ^ 2 * Real.exp (t / 2) * Real.exp (t / 2) = Real.exp (t * 2) := by
          rw [← ofReal_pow, ← ofReal_mul, ← ofReal_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
          congr 2; push_cast; ring
        rw [← p]
        simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          zero_smul, zero_add, smul_smul])
    exact this hx

end GoT.WardLib.SheetFrame
