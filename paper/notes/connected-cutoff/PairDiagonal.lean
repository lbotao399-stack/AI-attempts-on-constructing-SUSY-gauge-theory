import SignedVariation

/-! # Positive colour diagonals of the normalized chiral fiber

All colour selections occur with positive sign, including on backgrounds
with a zero massless vacuum. Each distinct physical bilinear contributes
the exact factor two in the amplitude comparison.
-/
namespace Paper.Occupied
open scoped ComplexOrder
noncomputable section
variable {N : ℕ+} (cut : Lattice N) (U : GaugeField N) (hu : Regular U)
include hu

theorem fiber_vacuum_eq :
    fiber cut U 1 / sigmaConstant N = gluinoIntegral cut U 0 0 := by
  have h := sigma_mass cut U hu 0 zero_lt_one
  have hg : gaussianOn (0 : FieldOp N) = 1 := by
    simp [gaussianOn,form,Finset.sum_range_succ',pow_succ]
  rw [Complex.ofReal_zero,zero_smul,hg,massPoly_eval,
    Complex.conj_eq_iff_re.mp (gluino_real cut U hu _)] at h
  rw [h,mul_div_cancel_left₀ _ sigmaConstant_ne]

theorem colour_product_le_signed {j : ℕ} (v : Fin j → Lattice N × Bool) (a : Fin j → Fin 3) :
    0 ≤ fiber cut U (List.ofFn fun i => colourPair (v i,a i)).prod / sigmaConstant N ∧
    fiber cut U (List.ofFn fun i => colourPair (v i,a i)).prod / sigmaConstant N ≤
      fiber cut U (List.ofFn fun i => signedPair (v i)).prod / sigmaConstant N := by
  have h (b : Fin j → Fin 3) :
      0 ≤ fiber cut U (List.ofFn fun i => colourPair (v i,b i)).prod / sigmaConstant N := by
    simpa only [List.map_ofFn,Function.comp_def] using
      colour_product_nonneg cut U hu (List.ofFn fun i => (v i,b i))
  refine ⟨h a,?_⟩
  simp_rw [signedPair_colours]
  rw [colour_expansion v colourPair,map_sum,Finset.sum_div]
  exact Finset.single_le_sum (fun b _ => h b) (Finset.mem_univ a)

theorem colour_product_le_amplitude (V : GaugeField (N*2)) {j : ℕ}
    (v : Fin j → Lattice N × Bool) (a : Fin j → Fin 3)
    (hd : Function.Injective (fun i => (v i).1)) :
    0 ≤ (fiber cut U (List.ofFn fun i => colourPair (v i,a i)).prod / sigmaConstant N).re ∧
    (fiber cut U (List.ofFn fun i => colourPair (v i,a i)).prod / sigmaConstant N).re ≤
      (amplitude cut U (List.ofFn fun i => latticeField (v i).1 V (.bilinear (v i).2)).prod).re /
        (2:ℝ)^j := by
  obtain ⟨ha,hb⟩ := colour_product_le_signed cut U hu v a
  refine ⟨(Complex.le_def.mp ha).1,?_⟩
  rw [separated_amplitude cut U hu V v hd,← Complex.ofReal_ofNat (n:=2),
    ← Complex.ofReal_pow,Complex.re_ofReal_mul,mul_div_cancel_left₀ _ (by positivity)]
  exact (Complex.le_def.mp hb).1

theorem colour_single_le (V : GaugeField (N*2)) (p : (Lattice N × Bool) × Fin 3) :
    0 ≤ (fiber cut U (colourPair p) / sigmaConstant N).re ∧
    (fiber cut U (colourPair p) / sigmaConstant N).re ≤
      (amplitude cut U (latticeField p.1.1 V (.bilinear p.1.2))).re / 2 := by
  simpa only [List.ofFn_succ,List.ofFn_zero,List.prod_cons,List.prod_nil,mul_one,pow_one] using
    colour_product_le_amplitude cut U hu V (fun _ : Fin 1 => p.1) (fun _ => p.2)
      (fun _ _ _ => Subsingleton.elim _ _)

theorem colour_double_le (V : GaugeField (N*2)) (p q : (Lattice N × Bool) × Fin 3)
    (hpq : p.1.1 ≠ q.1.1) :
    0 ≤ (fiber cut U (colourPair p * colourPair q) / sigmaConstant N).re ∧
    (fiber cut U (colourPair p * colourPair q) / sigmaConstant N).re ≤
      (amplitude cut U (latticeField p.1.1 V (.bilinear p.1.2) *
        latticeField q.1.1 V (.bilinear q.1.2))).re / 4 := by
  let v : Fin 2 → Lattice N × Bool := ![p.1,q.1]
  let a : Fin 2 → Fin 3 := ![p.2,q.2]
  have hd : Function.Injective (fun i => (v i).1) := by
    intro i j he
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hpq he).elim
    · exact (hpq he.symm).elim
    · rfl
  have h := colour_product_le_amplitude cut U hu V v a hd
  rw [show (2:ℝ)^2 = 4 by norm_num] at h
  simpa only [List.ofFn_succ,List.ofFn_zero,List.prod_cons,List.prod_nil,mul_one] using! h

end
end Paper.Occupied
