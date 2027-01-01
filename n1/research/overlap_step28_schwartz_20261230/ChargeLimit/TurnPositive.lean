import ChargeLimit.TurnFamily
import ChargeLimit.FluctGluino

/-! One strict positivity neighborhood for the actual massless Pfaffian at every volume and seam. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.ComplexLink

open Matrix
open Tree (Vec Mat)
variable {i j a b : Fin 3} {z : ℂ} {v : Vec}

open Relative (Bound)
open Propagator (green)
variable {N : ℕ+} {cut : Lattice N} {k : Fin 4} {A : Tree.Links N}
variable {u : Lattice N → ℝ} {L : Lattice N → Color} {s : ℝ}

open Chart.Coordinates (vector vector_bound total_nonneg total_norm)
variable {x : Lattice N} {P : Patch}

open Relative (core width)

open Force (chord)
open Forest (linkSq)
open Chart.Coordinates (data inside mass_le realize)

theorem from_field {r : ℝ} (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {N : ℕ+} (V : GaugeField N), linkSq chord V < δ →
      Tree.lift (data V) 1 = V ∧ length (data V) < r ∧
        Regular V := by
  obtain ⟨Q⟩ := Chart.Coordinates.patch zero_lt_one
  obtain ⟨ε,hε,hreg⟩ := regular
  have hq := Q.pos
  have hc := Q.large
  refine ⟨min ε (min (Q.width^2) (r^2/(3*Q.C^2))),
    lt_min hε (lt_min (by positivity) (by positivity)),?_⟩
  intro N V h
  obtain ⟨hv,hw⟩ := lt_min_iff.mp h
  obtain ⟨hx,ht⟩ := lt_min_iff.mp hw
  have hi := inside hx Q.pos
  refine ⟨realize Q hi,?_,hreg _ hv⟩
  apply lt_of_pow_lt_pow_left₀ 2 hr.le
  rw [length_sq]
  exact (mass_le Q hi).trans_lt ((lt_div_iff₀' (by positivity)).mp ht)

theorem positive :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {N : ℕ+} (V : GaugeField N), linkSq chord V < δ →
      Regular V ∧ ∀ cut : Lattice N, 0 < (gluinoIntegral cut V 0 0).re := by
  obtain ⟨D⟩ := exists_domain
  obtain ⟨δ,hδ,h⟩ := from_field D.pos
  refine ⟨δ,hδ,?_⟩
  intro N V hv
  obtain ⟨he,hl,hr⟩ := h V hv
  refine ⟨hr,fun cut => ?_⟩
  have ht := (D.physical (A:=data V) (t:=1) cut (by simpa using hl)).1
  rwa [he] at ht

theorem pf_positive :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {N : ℕ+} (V : GaugeField N), linkSq chord V < δ →
      0 < Fluctuation.pf V := by
  obtain ⟨δ,hδ,h⟩ := positive
  exact ⟨δ,hδ,fun V hV => (h V hV).2 _⟩

end ChargeLimit.ComplexLink
