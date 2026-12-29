import VacuumRank.Capacity
import VacuumRank.Envelope
import VacuumRank.Vacuum

/-! One common low compression, any number of lists of the same degree.
The response is a complex signed sum. The event needs no observer data. -/

namespace VacuumRank

open MeasureTheory Module

variable {Ω ι S : Type} [Fintype ι] [Fintype S] {k : ℕ}

structure Packet (Ω ι S : Type) [Fintype ι] (k : ℕ) where
  E : Ω → Matrix ι ι ℂ
  L : Ω → S → Matrix (Fin (2*k)) ι ℂ
  R : Ω → S → Matrix ι (Fin (2*k)) ℂ
  weight : Ω → S → ℂ
  pf : Ω → S → ℂ
  identity : ∀ x z, pf x z ^ 2 = (L x z * E x * R x z).det

variable (P : Packet Ω ι S k)

noncomputable def response (x : Ω) := ∑ z, P.weight x z * P.pf x z

def crowded : Set Ω := {x | 2*k ≤ (P.E x).rank}

theorem supported (x : Ω) (h : x ∉ crowded P) : response P x = 0 := by
  refine Finset.sum_eq_zero fun z _ => ?_
  have hz : P.pf x z = 0 := by
    by_contra hn
    exact h (low_capacity _ _ _ _ (P.identity x z) hn)
  rw [hz, mul_zero]

theorem response_le {D C : ℝ} (hD : 0 ≤ D) (x : Ω)
    (hw : ∑ z, ‖P.weight x z‖ ≤ C)
    (hd : ∀ z i j, ‖(P.L x z * P.E x * P.R x z) i j‖ ≤ D) :
    ‖response P x‖ ≤ C * price k D := by
  have hpos : 0 ≤ price k D := by unfold price; positivity
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hw hpos)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left
    (pf_bound _ _ (P.identity x z) hD (hd z)) (norm_nonneg _)

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- The same event works simultaneously for all observers of bounded rank.
Dependence on the entire draw is allowed. -/
theorem packet_law {Y : Ω → ℂ} (hY : Integrable Y μ) (hW : Integrable (response P) μ)
    (hA : MeasurableSet (crowded P))
    {D C g : ℝ} (hD : 0 < D) (hC : 0 < C)
    (hw : ∀ x, ∑ z, ‖P.weight x z‖ ≤ C)
    (hd : ∀ x z i j, ‖(P.L x z * P.E x * P.R x z) i j‖ ≤ D)
    (hg : (∫ x, ‖Y x - response P x‖ ∂μ) + g ≤ ‖∫ x, Y x ∂μ‖) :
    g / (C * price k D) ≤ μ.real (crowded P) ∧
    ∀ x ∈ crowded P, ∀ (T : Type) [AddCommGroup T] [Module ℂ T]
        (Q : (ι → ℂ) →ₗ[ℂ] T) (r j : ℕ),
      finrank ℂ (LinearMap.range Q) ≤ r → r + j ≤ 2*k →
        j ≤ finrank ℂ (LinearMap.range (P.E x).mulVecLin ⊓ LinearMap.ker Q :
          Submodule ℂ (ι → ℂ)) := by
  refine ⟨?_, fun x hx T _ _ Q r j hr hj => misses (P.E x) Q hr (hj.trans hx)⟩
  apply price_floor (mul_pos hC (price_pos k hD)) _ hg
  exact vacuum_bound hA hY hW
    (fun x _ => response_le P hD.le x (hw x) (hd x)) (supported P)

end VacuumRank

#print axioms VacuumRank.Packet
#print axioms VacuumRank.response
#print axioms VacuumRank.crowded
#print axioms VacuumRank.supported
#print axioms VacuumRank.response_le
#print axioms VacuumRank.packet_law
