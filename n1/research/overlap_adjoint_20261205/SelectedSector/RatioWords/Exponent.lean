import RatioWords.Active

/-! The centered part in (11.2) is exactly the sum of the signed ordered label layers, with the original affine constant. -/
namespace XuGap.RatioWords
noncomputable section
open scoped BigOperators

open Step17Source.Occupied.Marked
open Matrix ActualPhysicalWindowResidual851 ActualRatioEndpointEnvelope851
open WindowJets (Bounds Geometry decay)
variable {G I Γ : Type} {A E : Matrix G G ℝ} {d : G → G → ℝ}
  {σ P Q e a t L H K : ℝ}
open Sprint19 ActualSelectedGramWindowBinding851
open ActiveLaw (exponent)
open WindowLog (mean energy)
variable [Fintype G] [DecidableEq G] {R : Type} [Fintype R]

theorem exponent_eq (W : Windows I G) (Y : Rows G R)
    (O : NativeWindowRoster G) {g : ℝ} (hg : 0 < g) (z : W.active → ℝ) :
    let A := fullSelectedGram W Y
    let j := fullSelectedSource W Y
    let C := actualSymCovariance A O
    let w := mean A O j
    (exponent W Y C w g z : ℂ) = ((-energy W Y w / g^2 : ℝ) : ℂ) +
      (line A O j W.active g z + ∑' n, block A O j W.active g z n) := by
  dsimp only
  rw [linear_sum _ _ _ hg,exponent]
  simp only [block_sum _ _ _ hg,Complex.ofReal_add,Complex.ofReal_tsum]

end
end XuGap.RatioWords
#print axioms XuGap.RatioWords.exponent_eq
