import TargetThinNull.Pack

/-! The spectator acts on the right, preserving the full Grassmann order. -/

namespace TargetThinNull
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
  {m n : ℕ} {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W₀ : Word X.R → ℂ}

theorem pack_right (X : RawArray p N Z) (m n : ℕ) (D : SumOf X.R) (q : Word X.R) :
    pack X m n (extend D q) = pack X m n D * insertion X m n q := by
  induction D with
  | nil => simp [pack,extend]
  | cons t D ih =>
    have hu : insertion X m n (t.2 ++ q) = insertion X m n t.2 * insertion X m n q := by
      ext U : 1
      simp only [insertion,List.map_append,List.prod_append,Pi.mul_apply]
    change t.1 • insertion X m n (t.2 ++ q) + pack X m n (extend D q) =
      (t.1 • insertion X m n t.2 + pack X m n D) * insertion X m n q
    rw [hu,ih,add_mul,smul_mul_assoc]

theorem applied (hc : IsCutoff c) (X : RawArray p N Z) (β : ℕ → ℕ → ℝ)
    (m n : ℕ) (D : SumOf X.R) (q : Word X.R) :
    integral X c β m n (extend D q) =
      latticeIntegral (β m n) c (pack X m n D * insertion X m n q) := by
  rw [pack_integral hc,pack_right]

theorem single (X : RawArray p N Z) (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ)
    (m n : ℕ) (q : Word X.R) :
    integral X c β m n [(1,q)] = latticeIntegral (β m n) c (insertion X m n q) := by
  simp [integral]

end
end TargetThinNull

#print axioms TargetThinNull.pack_right
#print axioms TargetThinNull.applied
#print axioms TargetThinNull.single
