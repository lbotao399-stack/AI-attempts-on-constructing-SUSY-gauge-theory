import Paper.Ordered

/-! # Rotate columns of the mixing matrix, keeping the source labels fixed

The finite background index is read by varying a column phase.
All equalities are between unnormalized coefficients. -/

namespace Paper.Axial
open Matrix Complex MeasureTheory
open scoped Matrix.Norms.L2Operator SchwartzMap
noncomputable section
variable {N : ℕ+} {k : ℕ}

lemma rotate_rows (α : ℝ) (V : GaugeField (N*2)) (x : Fin k → Lattice N)
    (v : Fin k → Field → ℂ) :
    subst (siteRotation α) (shiftedFields V x v) =
      shiftedFields V x (fun j m => v j m * Complex.exp (I*α*(fieldChirality m : ℂ))) := by
  unfold shiftedFields
  simp only [map_list_prod,List.map_ofFn,Function.comp_def,map_sum,map_smul,shifted_rotation,smul_smul]

theorem rotate_word (α : ℝ) (U : GaugeField (N*2)) (r : Regular (fermionLinks U))
    (x : Fin k → Lattice N) (h : Function.Injective x) (v : Fin k → Field → ℂ) :
    let B := gaussian (onSpin (N:=N) chargeConj * overlap (opposite N) (fermionLinks U))
    let w := fun j m => v j m * Complex.exp (I*α*(fieldChirality m : ℂ))
    berezin (B * (List.ofFn fun j => ∑ m, w j m • latticeField (x j) U m).prod) =
      Complex.exp (I*α*latticeIndex (opposite N) (fermionLinks U)) *
      berezin (B * (List.ofFn fun j => ∑ m, v j m • latticeField (x j) U m).prod) := by
  obtain ⟨c,n,e⟩ := fiber_disjoint (N:=N)
  have d := fiber_rotation (opposite N) _ r α (shiftedFields U x v)
  rw [rotate_rows,e _ _ U k x h,e _ _ U k x h,mul_left_comm _ c] at d
  exact mul_left_cancel₀ n d

/-- All columns of all rows transform together, regardless of mixing.
The phase is outside the entire site sum. -/
theorem rotate_smeared (α a : ℝ) (Z : Matrix Field Field ℂ) (l : Fin k → Field)
    (f : 𝓢(Fin k → Space, ℂ)) (hf : TimeOrdered f)
    (U : GaugeField (N*2)) (r : Regular (fermionLinks U)) :
    let B := gaussian (onSpin (N:=N) chargeConj * overlap (opposite N) (fermionLinks U))
    let W := Matrix.of (fun i m => Z i m * Complex.exp (I*α*(fieldChirality m : ℂ)))
    berezin (B * smearedFields N a W l f U) =
      Complex.exp (I*α*latticeIndex (opposite N) (fermionLinks U)) *
      berezin (B * smearedFields N a Z l f U) := by
  intro B W
  simp only [smearedFields,Finset.mul_sum,map_sum,mul_smul_comm,map_smul,smul_eq_mul,W,of_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases e : f (fun j => position a (x j)) = 0
  · simp [e]
  have d := rotate_word α U r x (ordered_injective a f hf x e) (fun j => Z (l j))
  dsimp only at d
  unfold B
  rw [d,mul_left_comm]

theorem index_bound (a : ℝ) (Z : Matrix Field Field ℂ) (l : Fin k → Field)
    (f : 𝓢(Fin k → Space, ℂ)) (hf : TimeOrdered f)
    (U : GaugeField (N*2)) (r : Regular (fermionLinks U))
    (h : berezin (gaussian (onSpin (N:=N) chargeConj * overlap (opposite N) (fermionLinks U)) *
        smearedFields N a Z l f U) ≠ 0) :
    ∃ q : ℤ, |q| ≤ 2*(k:ℤ) ∧ latticeIndex (opposite N) (fermionLinks U) = q := by
  obtain ⟨m,_,s⟩ := smeared_index a Z l f hf U r h
  refine ⟨_,?_,s.symm⟩
  have b (j : Fin k) : |fieldChirality (m j)| ≤ 2 := by
    cases m j <;> simp only [fieldChirality] <;> split <;> norm_num
  calc
    _ ≤ ∑ j, |fieldChirality (m j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin k, (2:ℤ) := Finset.sum_le_sum fun j _ => b j
    _ = _ := by simp [mul_comm]

end
end Paper.Axial
