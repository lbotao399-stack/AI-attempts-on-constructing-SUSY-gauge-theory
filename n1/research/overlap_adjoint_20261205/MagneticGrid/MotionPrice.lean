import BandData
import WordTrials
import BandFloor

/-!
# Compare the occupied graph directly to the unperturbed word
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Matrix Module Submodule
open XuGap.ActualFiniteSU2OverlapU01 (Slot Op Config Site)
open XuGap.ActualMagneticGraphBound XuGap.ActualMagneticGraphClosure
variable {n K : ℕ} [NeZero n] {U : Config n} {ε δ B C D t : ℝ}

def distancePrice (B C D ε : ℝ) (n : ℕ) : ℝ :=
  |2*B+D| *(n:ℝ)⁻¹^2 + D*(C*(ε*(n:ℝ)⁻¹))

theorem occupied_difference (d : Band U B) (hD : 0 ≤ D) (p : pathPrice D)
    (hC : 0 ≤ C) (l : linkPrice C) (he : ε ∈ Set.Icc (0:ℝ) 1)
    (q : U ∈ patch (reference ε n) ((n:ℝ)⁻¹^4)) :
    nearWord d.F d.width (distancePrice B C D ε n) := by
  intro u
  have b := band_moved d hD p q u
  have hp := he.1
  have g := p n (by positivity) (l n ε he) d.width u
  rw [norm_sub_rev] at g
  refine ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add b g)).trans_eq ?_
  unfold distancePrice
  ring

theorem settled_price {η : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (he : 0 < ε)
    (tight : 2*η < ε/(6*(n:ℝ)))
    (large : 2*|2*B+D|/ε ≤ n) :
    0 ≤ distancePrice B C D ε n ∧
    (n:ℝ)*(distancePrice B C D ε n + η) ≤ (1+D*C)*ε := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have h := (div_le_iff₀ he).mp large
  rw [lt_div_iff₀ (by positivity : 0 < 6*(n:ℝ))] at tight
  have a : |2*B+D|/(n:ℝ) ≤ ε/2 :=
    (div_le_iff₀ hn).mpr (by linarith only [h])
  have eq : (n:ℝ)*(distancePrice B C D ε n+η) =
      |2*B+D|/(n:ℝ) + D*C*ε+n*η := by
    unfold distancePrice
    field_simp
    ring
  rw [eq]
  exact ⟨by unfold distancePrice; positivity,by linarith only [a,tight,he]⟩

theorem near_of_motion {a η : ℝ} (ht : t ≤ 1/1024) (ha : 0 ≤ a)
    (hη : 0 ≤ η) (price : (n:ℝ)*(a+η) ≤ t) {M F : Op n}
    (diff : ∀ v, ‖onFields M v - onFields F v‖ ≤ a*‖v‖)
    (v : Fields n) (hv : v ≠ 0) :
    ‖onFields M v - onFields F v‖ < ‖v‖ := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast NeZero.one_le
  have h := (le_mul_of_one_le_left (add_nonneg ha hη) hn).trans price
  exact (diff v).trans_lt (mul_lt_of_lt_one_left (norm_pos_iff.mpr hv) (by linarith))

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.occupied_difference
#print axioms XuGap.MagneticGrid.settled_price
#print axioms XuGap.MagneticGrid.near_of_motion
