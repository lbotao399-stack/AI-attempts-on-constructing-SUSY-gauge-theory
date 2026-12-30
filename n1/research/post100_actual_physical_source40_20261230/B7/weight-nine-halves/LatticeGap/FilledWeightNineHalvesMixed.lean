import LatticeGap.FilledWeightNineHalvesOddRead
/-! Full actual w9/2 single-label finite roster. The closed smooth curvature
jet chart omits a distinct coordinate in each of the four Bianchi equations.
The supplied DF stencil right inverse may use ALL raw derivative planes;
no exact lattice clover Bianchi relation is asserted. -/
noncomputable section
open scoped BigOperators Matrix
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
namespace LatticeGap.FilledWeightNineHalves
open FilledCentered FilledWeightSevenHalvesOddRead
variable {n : ℕ} [NeZero n]

abbrev Plane := FilledWeightSevenHalves.Plane
abbrev Spin := Fin 4
abbrev FDIndex := Plane × Fin 4 × Spin
abbrev FullDFIndex := (Fin 4 × Plane) × Spin
abbrev ClosedJet := {p : Fin 4 × Plane // ¬ p.1 < p.2.val.1}
abbrev DFIndex := ClosedJet × Spin
abbrev CubicIndex := {p : Spin × Spin × Spin // p.1 ≤ p.2.1 ∧ p.2.1 ≤ p.2.2}
abbrev TopIndex := FDIndex ⊕ DFIndex ⊕ CubicIndex
abbrev CurrentIndex := FilledWeightSevenHalves.CurrentIndex
abbrev ProfileIndex := FilledWeightFour.ProfileIndex
abbrev LowerIndex := ProfileIndex × CurrentIndex
abbrev MixedIndex := TopIndex ⊕ LowerIndex

theorem fd_count : Fintype.card FDIndex = 96 := by decide
theorem closedJet_count : Fintype.card ClosedJet = 20 := by decide
theorem df_count : Fintype.card DFIndex = 80 := by decide
theorem cubic_count : Fintype.card CubicIndex = 20 := by decide
theorem top_count : Fintype.card TopIndex = 196 := by
  change Fintype.card (FDIndex ⊕ DFIndex ⊕ CubicIndex) = 196
  simp only [Fintype.card_sum,fd_count,df_count,cubic_count]
theorem lower_count : Fintype.card LowerIndex = 120 := by decide
theorem mixed_count : Fintype.card MixedIndex = 316 := by
  change Fintype.card (TopIndex ⊕ LowerIndex) = 316
  simp only [Fintype.card_sum,top_count,lower_count]
  decide

def fdCarrier (p : FDIndex) : Raw :=
  fdSinglet p.1.val.1 p.1.val.2 p.2.1 p.2.2
def dfCarrier (p : FullDFIndex) : Raw :=
  dfSinglet p.1.2.val.1 p.1.2.val.2 p.1.1 p.2
def cubicCarrier (p : CubicIndex) : Raw :=
  cubicSinglet p.val.1 p.val.2.1 p.val.2.2

/-- The actual numerical stencil lift of the selected closed-jet coordinates:
all 96 raw DF stencils available. No omitted raw derivative is silently
identified or deleted on a finite gauge field. -/
def topRaw (J : DFIndex → FullDFIndex → ℂ) : TopIndex → Raw
  | .inl p => fdCarrier p
  | .inr (.inl p) => ∑ q, J p q • dfCarrier q
  | .inr (.inr p) => cubicCarrier p

theorem top_no_contact (a : ℝ) (ha : 0 < a) (U : Config n) (x : Site n)
    (J : DFIndex → FullDFIndex → ℂ) (p : TopIndex) :
    centeredPolyAt a U x (topRaw J p) = polyAt a U x (topRaw J p) := by
  rcases p with p|p|p
  · simp [topRaw,fdCarrier,fdSinglet_no_contact _ ha]
  · simp [topRaw,dfCarrier,dfSinglet_no_contact _ ha]
  · simp [topRaw,cubicCarrier,cubicSinglet_no_contact _ ha]

theorem top_read_zero (a : ℝ) (ha : 0 < a) (U : Config n) (m : ℝ) (x : Site n)
    (J : DFIndex → FullDFIndex → ℂ) (p : TopIndex) :
    berezin U m (polyAt a U x (topRaw J p)) = 0 := by
  rcases p with p|p|p
  · simp [topRaw,fdCarrier,fdSinglet_read_zero _ ha]
  · simp [topRaw,dfCarrier,dfSinglet_read_zero _ ha]
  · simp [topRaw,cubicCarrier,cubicSinglet_read_zero _ ha]

def orderedInverse (xs : List (Matrix MixedIndex MixedIndex ℂ)) : Matrix MixedIndex MixedIndex ℂ := by
  classical
  letI : DecidableEq MixedIndex := Classical.decEq _
  exact xs.reverse.foldl (fun A B => A * B) (fun i j => if i = j then 1 else 0)

def topReference (ar tr hr : ℝ) (v : TopIndex → ℂ) : MixedIndex → ℂ
  | .inl (.inl p) => ((ar ^ (-(9/2:ℝ))*tr*hr : ℝ):ℂ) * v (.inl p)
  | .inl (.inr (.inl p)) => ((ar ^ (-(9/2:ℝ))*tr*hr : ℝ):ℂ) * v (.inr (.inl p))
  | .inl (.inr (.inr p)) => ((ar ^ (-(9/2:ℝ))*hr^3 : ℝ):ℂ) * v (.inr (.inr p))
  | .inr _ => 0

def primaryColumn (aN ar tr hr : ℝ)
    (xs : List (Matrix MixedIndex MixedIndex ℂ)) (v : TopIndex → ℂ) : MixedIndex → ℂ :=
  ((ar^4*(aN/ar)^4 : ℝ):ℂ) • (orderedInverse xs *ᵥ topReference ar tr hr v)

def topCoeff (aN tN hN : ℝ) (z : MixedIndex → ℂ) : TopIndex → ℂ
  | .inl p => ((aN^(1/2:ℝ)/(tN*hN) : ℝ):ℂ) * z (.inl (.inl p))
  | .inr (.inl p) => ((aN^(1/2:ℝ)/(tN*hN) : ℝ):ℂ) * z (.inl (.inr (.inl p)))
  | .inr (.inr p) => ((aN^(1/2:ℝ)/hN^3 : ℝ):ℂ) * z (.inl (.inr (.inr p)))

def lowerCoeff (aN rho tN hN : ℝ) (z : MixedIndex → ℂ)
    (γ : ProfileIndex) (p : CurrentIndex) : ℂ :=
  ((aN^(-(1/2:ℝ))*rho^(FilledWeightFour.profileDegree γ)/(tN*hN) : ℝ):ℂ) * z (.inr (γ,p))

def topPolynomial (J : DFIndex → FullDFIndex → ℂ) (z : TopIndex → ℂ) : Raw :=
  ∑ p, z p • topRaw J p

def mixedPolynomial (J : DFIndex → FullDFIndex → ℂ) (aN rho tN hN : ℝ)
    (z : MixedIndex → ℂ) (f : ProfileIndex → ℂ) : Raw :=
  f (.inl ()) • topPolynomial J (topCoeff aN tN hN z) +
    ∑ γ, f γ • FilledWeightSevenHalves.selectedRaw (lowerCoeff aN rho tN hN z γ)

theorem mixed_no_contact (aN : ℝ) (ha : 0 < aN) (rho tN hN : ℝ) (U : Config n)
    (x : Site n) (J : DFIndex → FullDFIndex → ℂ) (z : MixedIndex → ℂ)
    (f : ProfileIndex → ℂ) :
    centeredPolyAt aN U x (mixedPolynomial J aN rho tN hN z f) =
      polyAt aN U x (mixedPolynomial J aN rho tN hN z f) := by
  simp only [mixedPolynomial,topPolynomial,map_add,map_sum,map_smul,top_no_contact _ ha,
    FilledWeightSevenHalves.selected_no_contact _ ha]

theorem mixed_read_zero (aN : ℝ) (ha : 0 < aN) (rho tN hN : ℝ)
    (U : Config n) (m : ℝ) (x : Site n) (J : DFIndex → FullDFIndex → ℂ)
    (z : MixedIndex → ℂ) (f : ProfileIndex → ℂ) :
    berezin U m (polyAt aN U x (mixedPolynomial J aN rho tN hN z f)) = 0 := by
  simp [mixedPolynomial,topPolynomial,map_add,map_sum,map_smul,top_read_zero _ ha,
    FilledWeightSevenHalvesOddRead.selected_read_zero _ ha]

def mixedSmear (J : DFIndex → FullDFIndex → ℂ) (aN rho tN hN : ℝ) (U : Config n)
    (z : MixedIndex → ℂ) (f : Site n → ProfileIndex → ℂ) : Obs n :=
  ∑ x, (((aN^4 : ℝ):ℂ)) • polyAt aN U x (mixedPolynomial J aN rho tN hN z (f x))

theorem mixed_mean_zero (aN : ℝ) (ha : 0 < aN) (rho tN hN β m : ℝ)
    (J : DFIndex → FullDFIndex → ℂ) (z : MixedIndex → ℂ) (f : Site n → ProfileIndex → ℂ) :
    expect β m (fun U => mixedSmear J aN rho tN hN U z f) = 0 := by
  unfold expect mixedSmear
  simp [map_sum,map_smul,mixed_read_zero _ ha]

#print axioms fd_count
#print axioms closedJet_count
#print axioms df_count
#print axioms cubic_count
#print axioms top_count
#print axioms lower_count
#print axioms mixed_count
#print axioms top_no_contact
#print axioms top_read_zero
#print axioms mixed_no_contact
#print axioms mixed_read_zero
#print axioms mixed_mean_zero
end LatticeGap.FilledWeightNineHalves
end
