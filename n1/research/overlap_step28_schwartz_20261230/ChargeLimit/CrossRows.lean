import ChargeLimit.CrossNormalized
import ChargeLimit.CrossSelect

/-! Volume-independent deletion estimates for the two internal
equations, including the integrability and the actual physical vacuum. -/
noncomputable section
open Paper Matrix
open scoped Matrix.Norms.L2Operator
namespace ChargeLimit.Cross
open Minor (Cover)
variable {N : ℕ+} {X Y : Grassmann N} {b c d f ρ : ℝ}

open Finite (MatrixZ letters mixed)
open MassBound (price row bill)
variable {t β : ℝ} {κ : SU2 → ℝ} {U : GaugeField (N*2)} {k : ℕ}

open Center (undo convertRaw delta append removed extra ext slots)
variable {x : Lattice N} {Z : MatrixZ} {l : Fin k → Paper.Field} {y : Fin k → Lattice N}

open Tail (ray ordinaryCost derivativeCost)
variable {m : ℕ}

open Center (read product selectPart)

theorem rows (Z : MatrixZ) (l : Fin k → Paper.Field) (β : ℝ) (hc : IsCutoff κ)
    (hf : Far x y m) (hm : 0 < m) (ht : t ∈ Set.Ioc (0:ℝ) 1) (α : Fin 4) :
    Small β κ (product (ext Z l y) (Center.link β hc x α))
      (linkCost α k t * loss N β κ Z l t m) ∧
    Small β κ (product (ext Z l y) (Center.spin β x α))
      (spinCost α k β t * loss N β κ Z l t m) := by
  obtain ⟨hl,hs⟩ := Center.two_rows Z l (hf.away hm) β hc α
  refine ⟨⟨hl.left,?_⟩,⟨hs.left,?_⟩⟩
  · unfold Center.product
    rw [hl.eq,norm_neg]
    exact normalized_link Z l β hc hf ht α
  unfold Center.product
  rw [hs.eq,norm_neg]
  exact normalized_spin Z l β hc hf ht α

theorem charged (hw : Finite.IndexWindow N κ) (he : ∀ j, Finite.EigenRow Z (l j))
    (hy : Function.Injective y) (β : ℝ) (hc : IsCutoff κ) (hf : Far x y m)
    (hm : 0 < m) (ht : t ∈ Set.Ioc (0:ℝ) 1) (α : Fin 4) (u : Bool) :
    Small β κ (product (ext Z l y) (selectPart u (Center.link β hc x α)))
      (linkCost α k t * loss N β κ Z l t m) ∧
    Small β κ (product (ext Z l y) (selectPart u (Center.spin β x α)))
      (spinCost α k β t * loss N β κ Z l t m) := by
  obtain ⟨hl,hs⟩ := rows Z l β hc hf hm ht α
  exact ⟨project hl hw he hy (Center.odd_link β hc x α) u,
    project hs hw he hy (Center.odd_spin β x α) u⟩

end ChargeLimit.Cross
