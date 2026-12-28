import LocalBounds.EightWords

/-!
# Adapter for the full Continuum construction of the energy pieces

This module uses the complete 214 source. It is not needed by the
prefix-only replay of the earlier estimates.
-/
noncomputable section
open MeasureTheory Set Topology Filter Asymptotics
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
open UniformGradient Compose Displace.Terms
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4500

local notation "lo" => 𝓝[>] (0:ℝ)

open Continuum (Sector Motion Ops Generators Charges)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Continuum.Sector D} {m : Continuum.Motion s}
    {g : Continuum.Generators m} {φ : Continuum.Grading s} {e : ℝ}

variable {q : Charges g φ} {z : Z} {w : Momentum} {v : ℂ}
    {x y : ℕ → ℝ → physicalSite q z w}
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]

theorem Compose.physical_pieces (s : Sector D) : aligned s s.pieces := by
  intro v n hn
  rw [s.pieces_read,Continuum.Sector.lower,if_neg hn.ne']

theorem Compose.physical_c2 {n : ℕ} {C : ℝ} {b : ContDiffBump (0:ℝ)}
    (S : Spread → SeparatedFields Bool s.pieces n C b) (hc : 0 ≤ C)
    (c : Bool → ContDiffBump (0:ℝ)) (R : Spread → ℕ → SeparatedFields Bool s.pieces n C b)
    (avg : ∀ a j i, TimeAverageOf ((R a j).field i) ((S a).field i)
      (timeDilate (timeBump (c i)) (2^j)))
    (left : ∀ a : Spread, ∀ j,
      (firstSite v (x j (a.2.val/2)) a.1).act =
        ((S a).field false).smear (timeDilate (timeBump (c false)) (2^j)))
    (right : ∀ a : Spread, ∀ j,
      (secondSite v (y j (-(a.2.val/2))) a.1).act =
        ((S a).field true).smear (timeDilate (timeBump (c true)) (2^j))) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (i : Fin 8), ∀ r : ℝ, 1 ≤ r → ∀ e ∈ Ioc (0:ℝ) 1,
      CauchySeq (siteBlock v x y e i r) ∧ ∀ j, ‖siteBlock v x y e i r j‖ ≤ M :=
  c2_sites (physical_pieces s) S hc c R avg left right

#print axioms XuGap.Compose.physical_pieces
#print axioms XuGap.Compose.physical_c2
end XuGap
