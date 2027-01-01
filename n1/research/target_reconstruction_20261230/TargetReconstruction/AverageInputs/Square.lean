import TargetReconstruction.AverageInputs.SquareMeasure
import TargetReconstruction.AverageInputs.SquareWords

namespace TargetReconstruction.Average
open Paper Complex MeasureTheory Filter
open scoped InnerProductSpace ComplexConjugate
noncomputable section

namespace Square
variable {V : Type} {T : Theory V}
  {n : ℕ} {a b : Fin n → V × Test} {t : ℝ}

/-- An indexing of the letters gives the same integral as the list. -/
theorem seen_indexed (T : Theory V) (w : Word V) (h : w.length = n)
    (ha : ∀ i, w.get i = a (Fin.cast h i)) :
    seenValue T w = ∫ x, weight a x * T.continued (fun i => (a i).1) (euclidean x) := by
  subst n
  have e : w.get = a := funext ha
  unfold seenValue
  rw [e]
  rfl

/-- The integral of a word indexed by a finite set uses the given order. -/
theorem seen_ofFn (T : Theory V) (a : Fin n → V × Test) :
    seenValue T (List.ofFn a) = ∫ x, weight a x * T.continued (fun i => (a i).1) (euclidean x) :=
  seen_indexed T _ List.length_ofFn (List.get_ofFn a)

/-- The vacuum component of the smeared vector gives the single word. -/
theorem single_value {F : (Fin n → Space) → T.H}
    (hi : Integrable fun x => weight a x • F x)
    (hv : ∀ y ∈ box a, T.continued (fun i => (a i).1) (euclidean y) = ⟪T.vacuum, F y⟫_ℂ) :
    seenValue T (List.ofFn a) = ⟪T.vacuum, ∫ x, weight a x • F x⟫_ℂ := by
  rw [seen_ofFn, ← integral_inner hi]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [inner_smul_right]
  by_cases hy : weight a y = 0
  · simp [hy]
  · rw [hv y (mem_box hy)]

variable [AddCommGroup V] [Module ℂ V] {o : Ops V}

/-- The smeared vector paired with itself gives the doubled word. -/
theorem double_value {F : (Fin n → Space) → T.H} (h : Matched o t a b)
    (hi : Integrable fun x => weight a x • F x)
    (hp : ∀ x ∈ box a, ∀ y ∈ box a,
      T.continued (Fin.append (fun i => o.star (a i.rev).1) (fun i => (a i).1))
        (euclidean (joint t x y)) = ⟪F x, F y⟫_ℂ) :
    seenValue T (List.ofFn b ++ List.ofFn a) =
      ⟪∫ x, weight a x • F x, ∫ y, weight a y • F y⟫_ℂ := by
  rw [← List.ofFn_fin_append, seen_ofFn, joint_integral t, ← average_inner hi]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [weight_joint h, labels_joint h, inner_smul_left, inner_smul_right, mul_assoc]
  by_cases hx : weight a p.1 = 0
  · simp [hx]
  by_cases hy : weight a p.2 = 0
  · simp [hy]
  rw [hp _ (mem_box hx) _ (mem_box hy), mul_left_comm]

/-- Smearing the point vectors realizes the two correlations with a single vector. -/
theorem smeared (hw : Wightman o T) (r : Regular T) (h : Matched o t a b)
    (d : Decreasing (List.ofFn b ++ List.ofFn a)) :
    ∃ K : T.H, seenValue T (List.ofFn a) = ⟪T.vacuum, K⟫_ℂ ∧
      seenValue T (List.ofFn b ++ List.ofFn a) = ⟪K, K⟫_ℂ := by
  obtain ⟨F, hc, hv, hp⟩ := vectors hw r t (fun i => (a i).1)
  have hs := box_below h d
  have hi := integrable_weight (compact_box d) (hc.mono hs)
  exact ⟨_, single_value hi (fun y hy => hv y (hs hy)),
    double_value h hi (fun x hx y hy => hp x (hs hx) y (hs hy))⟩

end Square

/-- Cauchy–Schwarz against the unit vacuum bounds the squared word by its double. -/
theorem squareNode : SquareNode := by
  intro V _ _ o T hw r w m h
  obtain ⟨n, a, b, t, rfl, rfl, hm, hd⟩ := Square.arrays h
  obtain ⟨K, h₁, h₂⟩ := Square.smeared hw r hm hd
  rw [h₁, h₂]
  have hk := norm_inner_le_norm (𝕜 := ℂ) T.vacuum K
  rw [hw.vacuum_unit, one_mul] at hk
  exact (pow_le_pow_left₀ (norm_nonneg _) hk 2).trans_eq
    (inner_self_eq_norm_sq (𝕜 := ℂ) K).symm

end
end TargetReconstruction.Average
