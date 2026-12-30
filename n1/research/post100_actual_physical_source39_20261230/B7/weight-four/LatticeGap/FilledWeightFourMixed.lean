import LatticeGap.FilledWeightFourInvariant
/-! Full concrete fixed-dimensional weight-four single-label roster:
85 top entries and six bilinears with value/first-derivative profiles.
The genuine chronological numerical inverse matrix list is an input, not
constructed by this finite dictionary. -/
noncomputable section
open scoped BigOperators Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
namespace LatticeGap.FilledWeightFour
open FilledCentered
variable {n : ℕ} [NeZero n]
abbrev ProfileIndex := Unit ⊕ Fin 4
abbrev PairIndex := FilledWeightThree.PairIndex
abbrev LowerIndex := ProfileIndex × PairIndex
abbrev MixedIndex := TopIndex ⊕ LowerIndex

theorem lower_count : Fintype.card LowerIndex = 30 := by decide
theorem mixed_count : Fintype.card MixedIndex = 115 := by decide

def profileDegree : ProfileIndex → ℕ
  | .inl _ => 0
  | .inr _ => 1

def orderedInverse (xs : List (Matrix MixedIndex MixedIndex ℂ)) : Matrix MixedIndex MixedIndex ℂ := by
  classical
  exact xs.reverse.prod

def topReference (ar tr hr : ℝ) (v : TopIndex → ℂ) : MixedIndex → ℂ
  | .inl (.inl p) => ((ar ^ (-4:ℝ)*tr^2 : ℝ):ℂ) * v (.inl p)
  | .inl (.inr p) => ((ar ^ (-4:ℝ)*hr^2 : ℝ):ℂ) * v (.inr p)
  | .inr _ => 0

def primaryColumn (aN ar tr hr : ℝ)
    (xs : List (Matrix MixedIndex MixedIndex ℂ)) (v : TopIndex → ℂ) : MixedIndex → ℂ :=
  ((ar^4*(aN/ar)^4 : ℝ):ℂ) • (orderedInverse xs *ᵥ topReference ar tr hr v)

def topCoeff (tN hN : ℝ) (z : MixedIndex → ℂ) : TopIndex → ℂ
  | .inl p => (((1/tN^2 : ℝ):ℂ)) * z (.inl (.inl p))
  | .inr p => (((1/hN^2 : ℝ):ℂ)) * z (.inl (.inr p))

/-- Ordinary Raw coefficient includes the true lower engineering conversion
a_N^(3-4), actual profile scale and spin normalization; profile value/first
derivative themselves are read once separately. -/
def lowerCoeff (aN rho hN : ℝ) (z : MixedIndex → ℂ)
    (γ : ProfileIndex) (p : PairIndex) : ℂ :=
  ((aN⁻¹ * rho^(profileDegree γ) / hN^2 : ℝ):ℂ) * z (.inr (γ,p))

def topPolynomial (z : TopIndex → ℂ) : Raw := ∑ p, z p • topRaw p

def mixedPolynomial (aN rho tN hN : ℝ) (z : MixedIndex → ℂ)
    (f : ProfileIndex → ℂ) : Raw :=
  f (.inl ()) • topPolynomial (topCoeff tN hN z) +
    ∑ γ, f γ • FilledWeightThree.selectedRaw (lowerCoeff aN rho hN z γ)

def mixedContact (aN rho hN : ℝ) (z : MixedIndex → ℂ)
    (f : ProfileIndex → ℂ) : ℂ :=
  ∑ γ, f γ * FilledWeightThree.selectedContact aN (lowerCoeff aN rho hN z γ)

theorem topPolynomial_mem (z : TopIndex → ℂ) : topPolynomial z ∈ polyDim 8 := by
  unfold topPolynomial
  exact Submodule.sum_mem _ (fun p _ => Submodule.smul_mem _ _ (top_mem p))

theorem topPolynomial_no_contact (hn : 1 < n) (a : ℝ) (ha : 0 < a)
    (U : Config n) (x : Site n) (z : TopIndex → ℂ) :
    centeredPolyAt a U x (topPolynomial z) = polyAt a U x (topPolynomial z) := by
  simp only [topPolynomial,map_sum,map_smul,top_no_contact hn _ ha]

theorem mixedPolynomial_contact (hn : 1 < n) (aN : ℝ) (ha : 0 < aN)
    (rho tN hN : ℝ) (U : Config n) (x : Site n)
    (z : MixedIndex → ℂ) (f : ProfileIndex → ℂ) :
    centeredPolyAt aN U x (mixedPolynomial aN rho tN hN z f) =
      polyAt aN U x (mixedPolynomial aN rho tN hN z f) +
        algebraMap ℂ (Obs n) (mixedContact aN rho hN z f) := by
  simp only [mixedPolynomial,mixedContact,map_add,map_sum,map_smul,
    topPolynomial_no_contact hn _ ha,FilledWeightThree.selectedRaw_centered _ ha,
    smul_add,Finset.sum_add_distrib,add_assoc]
  congr 2
  apply Finset.sum_congr rfl
  intro γ _
  simp [Algebra.smul_def,←map_mul]

#print axioms lower_count
#print axioms mixed_count
#print axioms topPolynomial_mem
#print axioms topPolynomial_no_contact
#print axioms mixedPolynomial_contact
end LatticeGap.FilledWeightFour
end
