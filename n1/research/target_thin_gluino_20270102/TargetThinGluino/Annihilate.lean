import TargetThinGluino.Smearing

/-! Annihilation is pointwise on the original Wilson support. The decomposition may depend on the entire field and is never integrated term by term. -/

namespace TargetThinGluino
noncomputable section
open Paper Matrix MeasureTheory TargetReconstruction TargetGenerationWords TargetThinVolume
open scoped Matrix.Norms.L2Operator ComplexOrder SchwartzMap
variable {p : ℕ → ℝ} {K : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
  {X : RawArray p K Z} {m n : ℕ} {c : SU2 → ℝ} {β : ℝ}

variable {δ : ℝ} {l w : Word X.R} {v : X.R} {f : Test} {r t : ℕ}
theorem smear_annihilate (hc : IsCutoff c) {U : Links (K m n)}
    (hw : wilsonWeight β c U ≠ 0)
    (hd : 0 < p m) (hs : Apart (p m) δ (l ++ (v,f) :: w))
    (hr : ∀ e ∈ l ++ w, reaches X r e.1)
    (hk : 2 * (p m / K m n) * (t + (r:ℝ)) < δ)
    {A : SiteRead (K m n)} (ha : ∀ x, A x U ∈ equationSpace t x U) :
    slot (charge (K m n) * dirac U) (insertion X m n l U) (insertion X m n w U)
      (smearOne (p m) f A U) = 0 := by
  unfold smearOne
  rw [map_sum]
  refine Finset.sum_eq_zero fun x _ => ?_
  have rd (b : Bool) (hx : wrapped (p m) b f (position (p m / K m n) x) ≠ 0)
      (i : Component (K m n)) (hi : distance i.1 x ≤ t) :
      absent i (insertion X m n l U) ∧ absent i (insertion X m n w U) :=
    both_absent (exclude hd hs hr hx hi hk) U
  simp only [map_smul, map_add]
  apply smul_eq_zero_of_right
  refine (congrArg₂ (· + ·) (show _ = (0 : ℂ) from ?_) (show _ = (0 : ℂ) from ?_)).trans (zero_add _)
  · by_cases hx : wrapped (p m) true f (position (p m / K m n) x) = 0
    · rw [hx, zero_smul]
    · rw [in_equation hc hw (rd true hx) (ha x), smul_zero]
  · by_cases hx : wrapped (p m) false f (position (p m / K m n) x) = 0
    · rw [hx, zero_smul]
    · rw [seam_equation hc hw (rd false hx) (ha x), smul_zero]

end
end TargetThinGluino

#print axioms TargetThinGluino.smear_annihilate
