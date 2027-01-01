import TargetLabelMotion.Null
import TargetLabelMotion.Minor

/-! The physical test now contains only bare lattice polynomials.
No target rotations or period-limit operation occur in its statement. -/

namespace TargetLabelMotion
open Matrix Complex TargetReconstruction Paper
open scoped ComplexConjugate
noncomputable section
open Filter
open scoped Topology SchwartzMap

variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
variable {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W : Word X.R → ℂ}
variable {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare} {ι : Bare →ₗ[ℂ] X.R}
  {ref : (Field → ℂ) →ₗ[ℂ] Bare}

theorem bare_value (h : IsBare X mix ι) (m n : ℕ) (w : Word Bare) :
    bareValue (p m) (β m n) c (N m n) (mix m n) w =
    X.value c β m n (relabel ι w) := by
  simp only [RawArray.value, bareValue, relabel, List.map_map, Function.comp_def, X.parity, h.field]

def table (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ)
    (mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare) (ref : (Field → ℂ) →ₗ[ℂ] Bare)
    (q : Index → Slot Bare) (m n : ℕ) : Matrix Index Index ℂ :=
  Matrix.of fun k l => bareValue (p m) (β m n) c (N m n) (mix m n)
    ((q k).fill (ref (unit l)))

/-- One positive margin per panel. The panel cannot vary with either index. -/
def test (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ)
    (mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare) (ref : (Field → ℂ) →ₗ[ℂ] Bare)
    (φ ψ : ℕ → ℕ) (q : Index → Slot Bare) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ i in atTop, ∃ᶠ n in atTop,
    ε ≤ ‖(table p N c β mix ref q (ψ i) (φ n)).det‖

theorem entry (h : IsBare X mix ι) (hc : IsCutoff c) (hp : Tendsto (fun i => p (ψ i)) atTop atTop)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (mono : StrictMono φ) (hn : NullReference X ι c β ref)
    (q : Slot Bare) (u : Field → ℂ) :
    Tendsto (fun t : ℕ × ℕ =>
      bareValue (p (ψ t.1)) (β (ψ t.1) (φ t.2)) c (N (ψ t.1) (φ t.2))
        (mix (ψ t.1) (φ t.2)) (q.fill (ref u))) stages
      (𝓝 (W ((q.map ι).fill (X.b u)))) := by
  rw [reference_row hc hp hS hW mono hn, Slot.fill_map]
  exact (ordered_value hp hS hW (relabel_ok ι (q.disjoint (ref u)))).congr fun _ =>
    (bare_value h _ _ _).symm

end
end TargetLabelMotion

#print axioms TargetLabelMotion.bare_value
#print axioms TargetLabelMotion.table
#print axioms TargetLabelMotion.test
#print axioms TargetLabelMotion.entry
