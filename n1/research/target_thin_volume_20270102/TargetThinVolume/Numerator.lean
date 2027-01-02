import TargetThinVolume.Positions

/-! Direct reading of the raw array. Every term uses the original wrapped fields, their spin parity, the factor a^4 per slot, the ordered product and the same lattice vacuum. -/

namespace TargetThinVolume
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
  {m n : ℕ} {φ ψ : ℕ → ℕ}
def vacuum (N : ℕ+) (β : ℝ) (c : SU2 → ℝ) : ℂ :=
  latticeIntegral (N := N) β c (fun _ => 1)

theorem vacuum_ne (N : ℕ+) (β : ℝ) (hc : IsCutoff c) : vacuum N β c ≠ 0 := by
  intro e
  have g := ((step03 (N := N)).2.2.1 β c hc).2.1
  unfold vacuum at e
  rw [e,zero_div] at g
  exact lt_irrefl _ g

def insertion (X : RawArray p N Z) (m n : ℕ) (w : Word X.R)
    (U : GaugeField (N m n * 2)) : Grassmann (N m n) :=
  (w.map fun e => ∑ x : Lattice (N m n), ((p m / N m n : ℝ) : ℂ)^4 •
    (wrapped (p m) true e.2 (position (p m / N m n) x) • X.Φ m n e.1 x U +
    wrapped (p m) false e.2 (position (p m / N m n) x) •
      X.Φ m n (X.turn (-1,-1) • e.1) x U)).prod

def integral (X : RawArray p N Z) (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ) (m n : ℕ)
    (D : SumOf X.R) : ℂ :=
  (D.map fun t => t.1 * latticeIntegral (β m n) c (insertion X m n t.2)).sum

def applySum {V : Type} (S : Word V → ℂ) (D : SumOf V) : ℂ :=
  (D.map fun t => t.1 * S t.2).sum

theorem one_Z (X : RawArray p N Z) (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ) (m n : ℕ)
    (D : SumOf X.R) :
    integral X c β m n D / vacuum (N m n) (β m n) c = applySum (X.value c β m n) D := by
  induction D with
  | nil => simp [integral,applySum]
  | cons t D ih =>
    change (_ + integral X c β m n D) / _ = _ + applySum _ D
    rw [add_div,ih,mul_div_assoc]
    rfl

end
end TargetThinVolume

#print axioms TargetThinVolume.vacuum
#print axioms TargetThinVolume.vacuum_ne
#print axioms TargetThinVolume.insertion
#print axioms TargetThinVolume.integral
#print axioms TargetThinVolume.applySum
#print axioms TargetThinVolume.one_Z
