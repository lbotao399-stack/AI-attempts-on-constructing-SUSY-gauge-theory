import Paper.RotateRows

/-! # Separate the indices with finitely many column rotations

No more than k+1 evaluations are needed at order k. The bound uses
the number of fields and is independent of the lattice size. -/

namespace Paper.Axial
open Matrix Complex MeasureTheory Finset
open scoped Matrix.Norms.L2Operator SchwartzMap
noncomputable section
variable {N : ℕ+} {k : ℕ}

/-- The integer frequency lies strictly inside one period. -/
lemma finite_phases (n : ℕ) (s : ℤ) (h : s.natAbs < n) :
    ∑ r ∈ range n, Complex.exp (r * (s * (2 * Real.pi * I) / (n:ℂ))) =
      if s = 0 then (n:ℂ) else 0 := by
  by_cases b : s = 0
  · simp [b]
  have u : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have v : (2 * Real.pi * I : ℂ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have a : Complex.exp (s * (2 * Real.pi * I) / (n:ℂ)) ≠ 1 := by
    intro e
    obtain ⟨m,t⟩ := Complex.exp_eq_one_iff.mp e
    have w : (s:ℂ) = n * (m:ℂ) := by
      apply mul_right_cancel₀ v
      rw [(div_eq_iff u).mp t]
      ring
    have g : (n:ℤ) ∣ s := ⟨m,by exact_mod_cast w⟩
    exact b (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs g (by simpa using h))
  simp only [Complex.exp_nat_mul,if_neg b]
  rw [geom_sum_eq a,← Complex.exp_nat_mul,mul_div_cancel₀ _ u,
    Complex.exp_int_mul_two_pi_mul_I,sub_self,zero_div]

/-- The label q means index 4q. The same phase applies to an entire
column, independently of the row and of the position of the insertion. -/
theorem index_projection (a : ℝ) (Z : Matrix Field Field ℂ) (l : Fin k → Field)
    (f : 𝓢(Fin k → Space, ℂ)) (hf : TimeOrdered f) (q : ℤ) (b : 2*|q| ≤ (k:ℤ))
    (U : GaugeField (N*2)) (g : Regular (fermionLinks U))
    (h : ∃ j : ℤ, latticeIndex (opposite N) (fermionLinks U) = 4*j) :
    let B := gaussian (onSpin (N:=N) chargeConj * overlap (opposite N) (fermionLinks U))
    let α := fun r : ℕ => Real.pi * r / (2 * ((k+1:ℕ):ℝ))
    let W := fun r => Matrix.of fun i m => Z i m * Complex.exp (I*α r*(fieldChirality m : ℂ))
    (∑ r ∈ range (k+1), Complex.exp (-I*α r*(4*q)) *
      berezin (B * smearedFields N a (W r) l f U)) / ((k+1:ℕ):ℂ) =
    if latticeIndex (opposite N) (fermionLinks U) = 4*q then
      berezin (B * smearedFields N a Z l f U) else 0 := by
  intro B α W
  let X := berezin (B * smearedFields N a Z l f U)
  obtain ⟨j,t⟩ := h
  have den : ((k+1:ℕ):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have e (r : ℕ) :
      Complex.exp (-I*α r*(4*q)) * berezin (B * smearedFields N a (W r) l f U) =
      Complex.exp (r * ((j-q:ℤ) * (2*Real.pi*I) / ((k+1:ℕ):ℂ))) * X := by
    have y : berezin (B * smearedFields N a (W r) l f U) =
        Complex.exp (I*α r*latticeIndex (opposite N) (fermionLinks U)) * X :=
      rotate_smeared (α r) a Z l f hf U g
    rw [y,t,← mul_assoc,← Complex.exp_add]
    congr 2
    unfold α
    have d : (k:ℂ) + 1 ≠ 0 := by simpa using den
    push_cast
    field_simp
    ring
  simp only [e,← Finset.sum_mul,t]
  change _ = if (4:ℂ) * j = 4 * q then X else 0
  by_cases h : X = 0
  · simp [h]
  obtain ⟨m,z,u⟩ := index_bound a Z l f hf U g h
  have w : m = 4*j := by exact_mod_cast u.symm.trans t
  have lq := le_abs_self q
  have uq := neg_le_abs q
  have d : (j-q).natAbs < k+1 := by
    rw [abs_le] at z
    omega
  rw [finite_phases _ _ d]
  by_cases l : j = q
  · subst j
    rw [sub_self,if_pos rfl,if_pos rfl,mul_div_cancel_left₀ _ den]
  have n : (4:ℂ) * j ≠ 4 * q := by
    intro e
    have u := mul_left_cancel₀ (show (4:ℂ) ≠ 0 by norm_num) e
    exact l (by exact_mod_cast u)
  rw [if_neg (sub_ne_zero.mpr l),if_neg n,zero_mul,zero_div]

end
end Paper.Axial
