import TargetThinNull.Word

/-! Form the polynomial in the actual exterior algebra before taking the expectation. -/

namespace TargetThinNull
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
  {m n : ℕ} {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W₀ : Word X.R → ℂ}

def pack (X : RawArray p N Z) (m n : ℕ) (D : SumOf X.R) : Observable (N m n) :=
  (D.map fun t => t.1 • insertion X m n t.2).sum

theorem pack_tame (X : RawArray p N Z) (m n : ℕ) (D : SumOf X.R) :
    Tame (pack X m n D) := by
  induction D with
  | nil =>
    rw [pack,List.map_nil,List.sum_nil]
    exact tame_const _
  | cons t D ih =>
    rw [pack,List.map_cons,List.sum_cons]
    exact (constant_multiple _ (insert_tame X m n t.2)).add ih

theorem pack_integral (hc : IsCutoff c) (X : RawArray p N Z) (β : ℕ → ℕ → ℝ)
    (m n : ℕ) (D : SumOf X.R) :
    integral X c β m n D = latticeIntegral (β m n) c (pack X m n D) := by
  induction D with
  | nil => simp [integral,pack,latticeIntegral]
  | cons t D ih =>
    change _ + integral X c β m n D =
      latticeIntegral _ _ (t.1 • insertion X m n t.2 + pack X m n D)
    rw [add hc _ (constant_multiple t.1 (insert_tame X m n t.2)) (pack_tame X m n D),scale_raw,ih]

end
end TargetThinNull

#print axioms TargetThinNull.pack
#print axioms TargetThinNull.pack_tame
#print axioms TargetThinNull.pack_integral
