import ChargeLimit.CloverLetter
import ChargeLimit.WardProfile
import ChargeLimit.Gamma

/-! Two bare currents and their linear combinations at finite regulator.
Only the current insertion changes. All external fields, contacts,
variations and both the numerator and denominator measures are fixed. -/
noncomputable section
open Paper Matrix MeasureTheory
namespace ChargeLimit.Clover
variable {N : ℕ+} {x y : Lattice N} {U : GaugeField N} {i j : Fin 4} {s t : Bool}
open ChargeLimit.Finite
open ChargeLimit.LatticeWard Contact
variable {β : ℝ} {c : SU2 → ℝ} {Z : MatrixZ} {k : ℕ}

def current (z y : ℂ) : Current N := fun x μ α U =>
  ∑ i, ∑ j, ∑ r, Physical.Frames.block z y (gamma i) (gamma j) (gamma μ) α r •
    letter x i j r U

theorem invariant (t : Paper.Lattice (N*2) → SU2) (z y : ℂ) (x : Lattice N) (μ α : Fin 4) :
    turned t (current z y x μ α) = current z y x μ α := by
  funext U
  simp only [turned,current,map_sum,map_smul]
  simp_rw [show ∀ i j r, subst (rotate (t ∘ fineSite)) (letter x i j r (gaugeTransform t U)) =
    letter x i j r U from fun i j r => congrFun (letter_invariant t x i j r) U]

theorem smooth (z y : ℂ) (x : Lattice N) (μ α : Fin 4) :
    Smooth (current z y x μ α) :=
  Smooth.sum _ fun i => Smooth.sum _ fun j => Smooth.sum _ fun r =>
    (letter_smooth x i j r).map
      (Physical.Frames.block z y (gamma i) (gamma j) (gamma μ) α r • LinearMap.id)

theorem admissible (N : ℕ+) (z y : ℂ) : Admissible (current (N:=N) z y) :=
  fun _ _ _ => (smooth _ _ _ _ _).tame

theorem replacement (β : ℝ) (hc : IsCutoff c) (z y : ℂ) (p : Lattice N)
    (α : Fin 4) (U : GaugeField (N*2)) :
    remainder β hc (current z y) p α U = Paper.breaking β (wilsonFamily N β hc) p α U -
      (β/4:ℂ) • divergence (current z y - Paper.current) p α U :=
  LatticeWard.change β hc (current z y) Paper.current p α U

theorem contacts (hz : Graded Z) (β : ℝ) (hc : IsCutoff c)
    (z y : ℂ) (α : Fin 4) (l : Fin k → Paper.Field) (x : Fin k → Lattice N)
    (f : Lattice N → ℂ) :
    (∑ i, f (x i) * contact β c α Z l x i) =
      (β/4:ℂ) * flux β c α (current z y) (letters Z l x) f +
        defect β hc α (current z y) (letters Z l x) f :=
  LatticeWard.ward hz (admissible N z y) β hc α l x f

end ChargeLimit.Clover
