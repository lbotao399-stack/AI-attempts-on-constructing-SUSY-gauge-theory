import XuGap.IntegratedSupport
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Identifying the full low-energy projection

The invariant subspace can have arbitrary multiplicity. Identify
the low projection with the joint spectral atom at zero using
vector measures on the full Hilbert space and polarization.
Use a strictly smaller cutoff to avoid including the mass edge.
-/
noncomputable section
open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace ENNReal
namespace XuGap

variable {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V]
    [SecondCountableTopology V] {H : Type*}

theorem integrated_future {Λ : Type*} [MeasurableSpace Λ] (ν : Measure Λ)
    {G : Λ → Type*} (μ : ∀ l, G l → Measure (ℝ × V)) (ρ : H → Measure (ℝ × V))
    (future : ∀ᵐ l ∂ν, ∀ p ∈ jointSupport (μ l), ‖p.2‖ ≤ p.1)
    (disintegrate : ∀ v, ∃ a : ∀ l, G l, ∀ S, IsOpen S →
      ρ v S = ∫⁻ l, μ l (a l) S ∂ν) :
    ∀ p ∈ jointSupport ρ, ‖p.2‖ ≤ p.1 := by
  intro p hp
  by_contra! hx
  let U := {q : ℝ × V | q.1 < ‖q.2‖}
  have hu : IsOpen U := isOpen_lt continuous_fst continuous_snd.norm
  obtain ⟨v,hv⟩ := hp U hu hx
  obtain ⟨a,e⟩ := disintegrate v
  apply hv
  rw [e U hu]
  refine Eq.trans (lintegral_congr_ae (g := fun _ => 0) ?_) lintegral_zero
  filter_upwards [future] with l hl
  exact support_null (μ l) U (fun q hq h => not_le_of_gt hq (hl q h)) (a l)

variable {d b : ℝ} {ρ : H → Measure (ℝ × V)}

theorem low_measure_eq_atom
    (future : ∀ p ∈ jointSupport ρ, ‖p.2‖ ≤ p.1)
    (gap : ∀ p ∈ jointSupport ρ, p = 0 ∨ d^2 ≤ p.1^2 - ‖p.2‖^2)
    (hb : 0 ≤ b) (hd : b < d) (x : H) :
    ρ x {p | p.1 ≤ b} = ρ x {0} := by
  symm
  refine measure_eq_measure_of_null_diff ?_ ?_
  · exact singleton_subset_iff.mpr hb
  refine support_null ρ _ ?_ x
  intro p hp h
  have h0 : p ≠ 0 := hp.2
  have hp' : p.1 ≤ b := hp.1
  have h1 : 0 ≤ p.1 := (norm_nonneg _).trans (future p h)
  have h2 := (gap p h).resolve_left h0
  nlinarith [sq_nonneg ‖p.2‖]

variable [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem low_projection_eq_atom
    (future : ∀ p ∈ jointSupport ρ, ‖p.2‖ ≤ p.1)
    (gap : ∀ p ∈ jointSupport ρ, p = 0 ∨ d^2 ≤ p.1^2 - ‖p.2‖^2)
    (hb : 0 ≤ b) (hd : b < d)
    (P Q : H →L[ℂ] H)
    (cut : ∀ x, ⟪P x,x⟫_ℂ = ↑((ρ x).real {p | p.1 ≤ b}))
    (atom : ∀ x, ⟪Q x,x⟫_ℂ = ↑((ρ x).real {0})) :
    P = Q := by
  have h : P.toLinearMap = Q.toLinearMap := by
    apply (ext_inner_map _ _).mp
    intro x
    change ⟪P x,x⟫_ℂ = ⟪Q x,x⟫_ℂ
    rw [cut,atom,Measure.real,Measure.real,low_measure_eq_atom future gap hb hd]
  exact ContinuousLinearMap.ext fun x => DFunLike.congr_fun h x

#print axioms XuGap.integrated_future
#print axioms XuGap.low_measure_eq_atom
#print axioms XuGap.low_projection_eq_atom
end XuGap
