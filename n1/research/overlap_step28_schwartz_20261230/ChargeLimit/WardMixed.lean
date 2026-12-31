import ChargeLimit.WardCentered

/-! Convert a two-point divergence into a combination of readings
in which each field's Euclidean phase has been removed. -/
noncomputable section
open Paper Filter Set MeasureTheory Complex
open scoped SchwartzMap Topology ContDiff InnerProductSpace
namespace ChargeLimit.LatticeWard
open Ordered
open Physical (partialTest)
variable {T : QuantumTheory} {L : Regulators} {k : ℕ}
open Physical (kin vacuum divCurrent partial_eq partial_compact TestFamily conserved)
open Tubes
variable {D : Data} {a b : Paper.Field} {f g : Test} {z y : ℂ} {α : Fin 4} {t : ℝ}

theorem gradient_last (hf : HasCompactSupport (⇑f)) (hg : HasCompactSupport (⇑g))
    (μ : Fin 4) :
    diff (axis (Fin.last 1) μ) (packetTest (twoSlots f g)) =
      packetTest (twoSlots f (partialTest g μ)) := by
  have hp : partials (trial hf hg) (Fin.last 1) μ = twoSlots f (partialTest g μ) := by
    funext i
    fin_cases i
    · change partials _ _ _ 0 = _
      rw [partials,Function.update_of_ne (by decide : (0:Fin 2) ≠ Fin.last 1)]
      rfl
    change partials _ _ _ (Fin.last 1) = _
    rw [partials,Function.update_self]
    rfl
  ext x
  exact (gradient (trial hf hg) (Fin.last 1) μ x).trans (by rw [hp]; rfl)

def mark (z y : ℂ) (μ α : Fin 4) (b : Paper.Field) :=
  time μ * lorentzRows z y μ α b

def mixed (D : Data) (z y : ℂ) (α : Fin 4) (a : Paper.Field) (f g : Test) :=
  ∑ μ, ∑ b, mark z y μ α b * pairAt D a b f (partialTest g μ)

lemma divergence_mixed (D : Data) (z y : ℂ) (α : Fin 4) (a : Paper.Field)
    (hf : HasCompactSupport (⇑f)) (hg : HasCompactSupport (⇑g)) :
    divergenceTest D (euclideanRows z y) α (first a) (packetTest (twoSlots f g)) =
      timeFactor a * mixed D z y α a f g := by
  rw [← wick_current]
  simp only [divergenceTest,wickRows,mixed,mark,pairAt,pair_factor,
    gradient_last hf hg,Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun b _ => ?_
  have ha := time_ne a
  have hb := time_ne b
  field_simp

end ChargeLimit.LatticeWard
