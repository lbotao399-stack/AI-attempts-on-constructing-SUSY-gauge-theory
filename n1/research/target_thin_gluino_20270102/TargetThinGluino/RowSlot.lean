import TargetThinGluino.Replace
import TargetThinRows.Pair

/-! The nonsymmetric contact price uses a single bare spectator. No measurable selection of coefficients in the equation space is needed. -/

namespace TargetThinGluino
noncomputable section
open Paper Matrix MeasureTheory TargetReconstruction TargetGenerationWords TargetThinVolume
open scoped Matrix.Norms.L2Operator ComplexOrder SchwartzMap
variable {p : ℕ → ℝ} {K : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
  {X : RawArray p K Z} {m n : ℕ} {c : SU2 → ℝ} {β : ℝ}

open TargetThinRows TargetThinNull TargetThinRank
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {ν r t : ℕ}
theorem row_slot {w : Word X.R} {f : Test} {δ : ℝ} (hc : IsCutoff c)
    (hd : 0 < p m) (hs : Apart (p m) δ ((0,f) :: w))
    (hr : ∀ e ∈ w, reaches X r e.1) (hk : 2 * (p m / K m n) * (t + (r:ℝ)) < δ)
    {A : SiteRead (K m n)} (he : sameClass β c t A 0) :
    latticeIntegral β c (smearOne (p m) f A * insertion X m n w) = 0 := by
  have h := integral_replace (X := X) (l := []) (v := 0) (w := w) (f := f)
    hc hd hs hr hk he
  have e : ∀ B : SiteRead (K m n),
      inContext X m n [] w f B = smearOne (p m) f B * insertion X m n w := by
    intro B
    funext U
    simp only [inContext, Pi.mul_apply, insertion, List.map_nil, List.prod_nil, one_mul]
  rw [e, e] at h
  rw [h]
  simp [latticeIntegral, smear_zero]

theorem slot_deleted {w : Word X.R} {δ : ℝ} (hc : IsCutoff c)
    (hd : 0 < p m) (hr : ∀ e ∈ w, reaches X r e.1)
    (hk : 2 * (p m / K m n) * (t + (r:ℝ)) < δ)
    (R : Fin ν → Observable (K m n)) (ht : ∀ j, Tame (R j))
    (hE : ∀ j, ∃ (f : Test) (A : SiteRead (K m n)),
      R j = smearOne (p m) f A ∧ Apart (p m) δ ((0,f) :: w) ∧ sameClass β c t A 0)
    (y b d : ℝ) :
    Deleted c β R (insertion X m n w) y 0 b d := by
  intro j
  obtain ⟨f,A,hR,hs,hA⟩ := hE j
  refine ⟨ht j, ?_, ?_⟩
  · have hs' : Apart (p m) δ ([(0,f)] : Word X.R) :=
      ⟨by simpa using hs.1 (0,f) List.mem_cons_self, List.pairwise_singleton ..⟩
    have u := row_slot hc hd hs' (n := n) (by simp) hk hA
    have e : insertion X m n [] = 1 := by funext U; rfl
    rwa [hR, ← mul_one (smearOne (p m) f A), ← e]
  · rw [hR, row_slot hc hd hs hr hk hA]
    simp [discount]

end
end TargetThinGluino

#print axioms TargetThinGluino.row_slot
#print axioms TargetThinGluino.slot_deleted
