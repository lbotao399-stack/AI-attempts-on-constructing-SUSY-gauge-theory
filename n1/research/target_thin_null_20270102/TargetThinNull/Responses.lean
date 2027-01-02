import TargetThinNull.Identity

/-! Two integrated identities suffice. A pointwise identity of actual insertions supplies both on the opposite seam. -/

namespace TargetThinNull
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
  {m n : ℕ} {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W₀ : Word X.R → ℂ}

def identities (X : RawArray p N Z) (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ)
    (m n : ℕ) (D : SumOf X.R) (q : Word X.R) (s : ℂ) (R G : Observable (N m n)) : Prop :=
  let z := vacuum (N m n) (β m n) c
  let I := @latticeIntegral (N m n) (β m n) c
  integral X c β m n (extend D q) - (-s) * integral X c β m n [(1,q)] =
    I (R * insertion X m n q) - I (G * insertion X m n q) ∧
  integral X c β m n D - (-s) * z = I R - I G

theorem from_field (hc : IsCutoff c) (β : ℕ → ℕ → ℝ)
    {D : SumOf X.R} (q : Word X.R) {s : ℂ} {R G : Observable (N m n)}
    (r : Tame R) (g : Tame G)
    (e : pack X m n D = R - G - s • (1 : Observable (N m n))) :
    identities X c β m n D q s R G := by
  constructor
  · rw [applied hc,single]
    exact literal hc _ r g (insert_tame X m n q) e
  · rw [pack_integral hc]
    have w : Tame (1 : Observable (N m n)) := tame_const _
    have h := literal hc (β m n) r g w e
    simp only [mul_one] at h
    exact h

end
end TargetThinNull

#print axioms TargetThinNull.identities
#print axioms TargetThinNull.from_field
