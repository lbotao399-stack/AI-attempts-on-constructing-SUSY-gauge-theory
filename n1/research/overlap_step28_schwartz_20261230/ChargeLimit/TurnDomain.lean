import ChargeLimit.TurnAssemble
import ChargeLimit.TurnRegular
import ChargeLimit.JointEstimate

/-! A common Wilson neighborhood for all volumes, directions and complex rays. -/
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

variable {t : ℝ}

structure Domain where
  radius : ℝ
  pos : 0 < radius
  small : ∀ {N : ℕ+} (cut : Lattice N) (A : Tree.Links N) (z : ℂ),
    length A * ‖z‖ < radius → Bound cut (wilson cut A z - core cut) width
  real : ∀ {N : ℕ+} (A : Tree.Links N) (t : ℝ),
    length A * |t| < radius → Regular (Tree.lift A t)

theorem exists_domain : Nonempty Domain := by
  obtain ⟨P⟩ := exists_patch
  obtain ⟨ε,hε,hreg⟩ := regular
  obtain ⟨δ,hδ,ht⟩ := Chart.Coordinates.total_small hε zero_lt_one
  let d := min P.radius (min (width/(4800 * P.K)) (Real.sqrt δ))
  have hw := Relative.width_pos
  have hk := P.pos
  have hd : 0 < d := lt_min P.positive (lt_min (by positivity) (by positivity))
  refine ⟨⟨d,hd,?_,?_⟩⟩
  · intro N cut A z h
    obtain ⟨hu,hv⟩ := lt_min_iff.mp h
    have hs := (lt_div_iff₀' (by positivity : 0 < 4800 * P.K)).mp (lt_min_iff.mp hv).1
    rw [mul_assoc] at hs
    have he : P.K * (length A * ‖z‖) ≤ 1 := by
      unfold Relative.width at hs
      linarith only [hs]
    exact (assemble cut hu he).mono hs.le
  intro N A t h
  have h1 := (lt_min_iff.mp (lt_min_iff.mp h).2).2
  rw [mul_comm,← length_scale, length] at h1
  rw [← Gibbs.ray]
  exact hreg _ (ht _ (lt_of_not_ge fun he => h1.not_ge (Real.sqrt_le_sqrt he))).2.2

end ChargeLimit.ComplexLink
