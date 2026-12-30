import LatticeGap.FilledWeightFiveTop
/-! Actual primary weight-five mixed coefficient space. All 460 top,
425 weight-four profile and 90 weight-three profile coordinates; supplied
actual selected inverse list and smooth first-curvature-jet right inverse.
Every internal fine contact is the explicit numerical scalar. -/
noncomputable section
open scoped BigOperators Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
namespace LatticeGap.FilledWeightFive
open FilledCentered
variable {n : ℕ} [NeZero n]

abbrev Profile1 := FilledWeightFour.ProfileIndex
abbrev Profile2 := Profile1 ⊕ SymPair
abbrev TopFourIndex := FilledWeightFour.TopIndex
abbrev PairIndex := FilledWeightThree.PairIndex
abbrev LowerFourIndex := Profile1 × TopFourIndex
abbrev LowerThreeIndex := Profile2 × PairIndex
abbrev MixedIndex := TopIndex ⊕ LowerFourIndex ⊕ LowerThreeIndex

theorem profile1_count : Fintype.card Profile1 = 5 := by decide
theorem profile2_count : Fintype.card Profile2 = 15 := by
  change Fintype.card (Profile1 ⊕ SymPair) = _
  rw [Fintype.card_sum,profile1_count,sym_count]
theorem pair_count : Fintype.card PairIndex = 6 := by decide
theorem lowerFour_count : Fintype.card LowerFourIndex = 425 := by
  change Fintype.card (Profile1 × TopFourIndex) = _
  simp only [Fintype.card_prod,profile1_count,FilledWeightFour.top_count]
theorem lowerThree_count : Fintype.card LowerThreeIndex = 90 := by
  change Fintype.card (Profile2 × PairIndex) = _
  simp only [Fintype.card_prod,profile2_count,pair_count]
theorem mixed_count : Fintype.card MixedIndex = 975 := by
  change Fintype.card (TopIndex ⊕ LowerFourIndex ⊕ LowerThreeIndex) = _
  rw [Fintype.card_sum,top_count,Fintype.card_sum,lowerFour_count,lowerThree_count]

def profileDegree : Profile2 → ℕ
  | .inl γ => FilledWeightFour.profileDegree γ
  | .inr _ => 2

def orderedInverse (xs : List (Matrix MixedIndex MixedIndex ℂ)) : Matrix MixedIndex MixedIndex ℂ := by
  classical
  letI : DecidableEq MixedIndex := Classical.decEq _
  exact xs.reverse.foldl (fun A B => A * B) (fun i j => if i=j then 1 else 0)

def topReference (ar tr hr : ℝ) (v : TopIndex → ℂ) : MixedIndex → ℂ
  | .inl (.inl p) => ((ar^(-5:ℝ)*tr^2:ℝ):ℂ) * v (.inl p)
  | .inl (.inr (.inl p)) => ((ar^(-5:ℝ)*hr^2:ℝ):ℂ) * v (.inr (.inl p))
  | .inl (.inr (.inr (.inl p))) => ((ar^(-5:ℝ)*hr^2:ℝ):ℂ) * v (.inr (.inr (.inl p)))
  | .inl (.inr (.inr (.inr p))) => ((ar^(-5:ℝ)*tr*hr^2:ℝ):ℂ) * v (.inr (.inr (.inr p)))
  | .inr _ => 0

def primaryColumn (aN ar tr hr : ℝ) (xs : List (Matrix MixedIndex MixedIndex ℂ))
    (v : TopIndex → ℂ) : MixedIndex → ℂ :=
  ((ar^4*(aN/ar)^4 : ℝ):ℂ) • (orderedInverse xs *ᵥ topReference ar tr hr v)

def topCoeff (aN tN hN : ℝ) (z : MixedIndex → ℂ) : TopIndex → ℂ
  | .inl p => ((aN/tN^2:ℝ):ℂ)*z (.inl (.inl p))
  | .inr (.inl p) => ((aN/hN^2:ℝ):ℂ)*z (.inl (.inr (.inl p)))
  | .inr (.inr (.inl p)) => ((aN/hN^2:ℝ):ℂ)*z (.inl (.inr (.inr (.inl p))))
  | .inr (.inr (.inr p)) => ((aN/(tN*hN^2):ℝ):ℂ)*z (.inl (.inr (.inr (.inr p))))

def lowerFourCoeff (rho tN hN : ℝ) (z : MixedIndex → ℂ)
    (γ : Profile1) : TopFourIndex → ℂ
  | .inl p => ((rho^(FilledWeightFour.profileDegree γ)/tN^2:ℝ):ℂ)*z (.inr (.inl (γ,.inl p)))
  | .inr p => ((rho^(FilledWeightFour.profileDegree γ)/hN^2:ℝ):ℂ)*z (.inr (.inl (γ,.inr p)))

def lowerThreeCoeff (aN rho hN : ℝ) (z : MixedIndex → ℂ)
    (γ : Profile2) (p : PairIndex) : ℂ :=
  ((aN⁻¹*rho^(profileDegree γ)/hN^2:ℝ):ℂ)*z (.inr (.inr (γ,p)))

def topPolynomial (J : FDFIndex → FullFDFIndex → ℂ) (z : TopIndex → ℂ) : Raw :=
  ∑ p, z p • topRaw J p

def topPolynomialContact (a : ℝ) (z : TopIndex → ℂ) : ℂ :=
  ∑ p, z p * topContact a p

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem topPolynomial_centered (hn : 2<n) (a : ℝ) (ha : 0<a) (U : Config n) (x : Site n)
    (J : FDFIndex → FullFDFIndex → ℂ) (z : TopIndex → ℂ) :
    centeredPolyAt a U x (topPolynomial J z) = polyAt a U x (topPolynomial J z) +
      algebraMap ℂ (Obs n) (topPolynomialContact a z) := by
  simp only [topPolynomial,topPolynomialContact,map_sum,map_smul,top_centered hn _ ha,
    smul_add,Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  simp [Algebra.smul_def,←map_mul]

def mixedPolynomial (J : FDFIndex → FullFDFIndex → ℂ) (aN rho tN hN : ℝ)
    (z : MixedIndex → ℂ) (f : Profile2 → ℂ) : Raw :=
  (f (.inl (.inl ())) • topPolynomial J (topCoeff aN tN hN z) +
    ∑ γ : Profile1, f (.inl γ) • FilledWeightFour.topPolynomial (lowerFourCoeff rho tN hN z γ)) +
    ∑ γ : Profile2, f γ • FilledWeightThree.selectedRaw (lowerThreeCoeff aN rho hN z γ)

def mixedContact (aN rho tN hN : ℝ) (z : MixedIndex → ℂ) (f : Profile2 → ℂ) : ℂ :=
  f (.inl (.inl ())) * topPolynomialContact aN (topCoeff aN tN hN z) +
    ∑ γ : Profile2, f γ * FilledWeightThree.selectedContact aN (lowerThreeCoeff aN rho hN z γ)

theorem mixed_centered (hn : 2<n) (aN : ℝ) (ha : 0<aN) (rho tN hN : ℝ)
    (U : Config n) (x : Site n) (J : FDFIndex → FullFDFIndex → ℂ)
    (z : MixedIndex → ℂ) (f : Profile2 → ℂ) :
    centeredPolyAt aN U x (mixedPolynomial J aN rho tN hN z f) =
      polyAt aN U x (mixedPolynomial J aN rho tN hN z f) +
        algebraMap ℂ (Obs n) (mixedContact aN rho tN hN z f) := by
  simp only [mixedPolynomial,mixedContact,map_add,map_sum,map_smul,
    topPolynomial_centered hn _ ha,FilledWeightFour.topPolynomial_no_contact (n:=n) (show 1<n by omega) _ ha,
    FilledWeightThree.selectedRaw_centered _ ha,smul_add,Finset.sum_add_distrib]
  have hmap (r s : ℂ) : r • (algebraMap ℂ (Obs n)) s = (algebraMap ℂ (Obs n)) (r*s) := by
    simp [Algebra.smul_def,←map_mul]
  simp only [hmap]
  abel

#print axioms profile1_count
#print axioms profile2_count
#print axioms pair_count
#print axioms lowerFour_count
#print axioms lowerThree_count
#print axioms mixed_count
#print axioms topPolynomial_centered
#print axioms mixed_centered
end LatticeGap.FilledWeightFive
end
