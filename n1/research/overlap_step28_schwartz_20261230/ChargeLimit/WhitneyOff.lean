import ChargeLimit.WhitneyWeak

/-! The angle of the trial field with the fluctuation space is
controlled by one coarse difference on its curvature. -/
noncomputable section
open Paper
namespace ChargeLimit.Whitney
variable {N : ℕ+} {i j k : Fin 4}

variable {b c : Bit} {x y : Lattice N}

variable {A B : Edges N} {a : Edges (N*2)} {F G : Faces N} {f g : Scalar N}

variable {Z : Faces (N*2)}

lemma plane_dot (F : Faces N) (Z : Faces (N*2)) (i j : Fin 4) :
    dot (spread F i j) (Z i j) =
      (∑ b : Bit, dot (mix (F i j) (base b i j)) (slice (Z i j) (offset b))) / 4 := by
  rw [dot,sum (fun y => spread F i j y * Z i j y),Finset.sum_comm]
  simp only [spread_node,div_mul_eq_mul_div,← Finset.sum_div]
  rfl

theorem plane_off (A : Edges N) (hz : Z ∈ vertical N) (i j : Fin 4) :
    |dot (spread (curl A) i j) (Z i j)| ≤ 32 * (roughness (curl A) * total Z) := by
  have h₁ := roughness_nonneg (curl A)
  have h₂ := total_nonneg Z
  by_cases h : i = j
  · subst j
    rw [plane_dot,diag]
    simp [mix,dot,blend]
    positivity
  rw [plane_dot,abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]
  refine le_trans (div_le_div_of_nonneg_right (weak (curl A i j) hz h) (by norm_num)) ?_
  have hh : rough (curl A i j) ≤ roughness (curl A) :=
    Real.sqrt_le_sqrt (component_vary _ _ _)
  linarith only [mul_le_mul_of_nonneg_right hh h₂]

theorem off (A : Edges N) (hz : Z ∈ vertical N) :
    |pairFaces (spread (curl A)) Z| ≤ 512 * (roughness (curl A) * total Z) := by
  rw [pairFaces]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ => plane_off A hz i j)).trans_eq ?_)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  ring

end ChargeLimit.Whitney
