import TargetThinGluino.Annihilate

/-! Delete a whole local equation space before integration. All other slots, the order and the original vacuum are fixed. -/

namespace TargetThinGluino
noncomputable section
open Paper Matrix MeasureTheory TargetReconstruction TargetGenerationWords TargetThinVolume
open scoped Matrix.Norms.L2Operator ComplexOrder SchwartzMap
variable {p : ℕ → ℝ} {K : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
  {X : RawArray p K Z} {m n : ℕ} {c : SU2 → ℝ} {β : ℝ}

variable {δ : ℝ} {l w : Word X.R} {v : X.R} {f : Test} {r t : ℕ}
def sameClass (β : ℝ) (c : SU2 → ℝ) {N : ℕ+} (t : ℕ) (A B : SiteRead N) : Prop :=
  ∀ U, wilsonWeight β c U ≠ 0 → ∀ x, A x U - B x U ∈ equationSpace t x U

theorem integral_replace (hc : IsCutoff c)
    (hd : 0 < p m) (hs : Apart (p m) δ (l ++ (v,f) :: w))
    (hr : ∀ e ∈ l ++ w, reaches X r e.1)
    (hk : 2 * (p m / K m n) * (t + (r:ℝ)) < δ)
    {A B : SiteRead (K m n)} (he : sameClass β c t A B) :
    latticeIntegral β c (inContext X m n l w f A) =
    latticeIntegral β c (inContext X m n l w f B) := by
  apply integral_congr_ae
  filter_upwards with U
  by_cases hw : wilsonWeight β c U = 0
  · rw [hw, Complex.ofReal_zero, zero_mul, zero_mul]
  apply congrArg (fun z : ℂ => (wilsonWeight β c U : ℂ) * z)
  have h := smear_annihilate hc hw hd hs hr hk (A := A - B) (he U hw)
  rw [smear_sub, map_sub, sub_eq_zero] at h
  exact h

theorem original_replace {β' : ℕ → ℕ → ℝ} (hc : IsCutoff c)
    (hd : 0 < p m) (hs : Apart (p m) δ (l ++ (v,f) :: w))
    (hr : ∀ e ∈ l ++ w, reaches X r e.1)
    (hk : 2 * (p m / K m n) * (t + (r:ℝ)) < δ)
    {B : SiteRead (K m n)} (he : sameClass (β' m n) c t (X.Φ m n v) B) :
    X.value c β' m n (l ++ (v,f) :: w) =
      expectation (β' m n) c (inContext X m n l w f B) := by
  change expectation (β' m n) c (insertion X m n (l ++ (v,f) :: w)) = _
  rw [splice, expectation, expectation, integral_replace hc hd hs hr hk he]

theorem zero_class {β' : ℕ → ℕ → ℝ} (hc : IsCutoff c)
    (hd : 0 < p m) (hs : Apart (p m) δ (l ++ (v,f) :: w))
    (hr : ∀ e ∈ l ++ w, reaches X r e.1)
    (hk : 2 * (p m / K m n) * (t + (r:ℝ)) < δ)
    (he : sameClass (β' m n) c t (X.Φ m n v) 0) :
    X.value c β' m n (l ++ (v,f) :: w) = 0 := by
  rw [original_replace hc hd hs hr hk he]
  simp [expectation, latticeIntegral, inContext, smear_zero]

end
end TargetThinGluino

#print axioms TargetThinGluino.sameClass
#print axioms TargetThinGluino.integral_replace
#print axioms TargetThinGluino.original_replace
#print axioms TargetThinGluino.zero_class
