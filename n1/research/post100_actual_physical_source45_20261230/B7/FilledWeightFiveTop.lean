import LatticeGap.FilledWeightFiveCarrier
/-! Literal actual weight-five top roster with all raw stencils for the
supplied numerical smooth curvature-jet right inverse; true numerical
contact of the two derivative-pair families. -/
noncomputable section
open scoped BigOperators Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
namespace LatticeGap.FilledWeightFive
open FilledCentered
variable {n : ℕ} [NeZero n]

def secondSymPair (μ ν α β : Fin 4) (c : Fin 3) : Raw :=
  (1/2:ℂ) • (secondRaw μ ν α β c + secondRaw ν μ α β c)
def secondSinglet (μ ν α β : Fin 4) : Raw := ∑ c : Fin 3, secondSymPair μ ν α β c
def gradSinglet (μ ν α β : Fin 4) : Raw := ∑ c : Fin 3, gradRaw μ ν α β c
def fdfSinglet (ρ σ ξ ν μ : Fin 4) : Raw := ∑ c : Fin 3, fdfRaw ρ σ ξ ν μ c
def fllSinglet (ρ σ α β : Fin 4) : Raw :=
  fllRaw ρ σ α β 0 1 2 + fllRaw ρ σ α β 1 2 0 + fllRaw ρ σ α β 2 0 1 -
  fllRaw ρ σ α β 0 2 1 - fllRaw ρ σ α β 1 0 2 - fllRaw ρ σ α β 2 1 0

def secondContact (a : ℝ) (μ ν α β : Fin 4) : ℂ :=
  3 * ((a ^ (-(5:ℝ)) : ℝ):ℂ) * (if μ=ν then -(1/2:ℂ)*(-chargeSpin α β) else 0)
def gradContact (a : ℝ) (μ ν α β : Fin 4) : ℂ :=
  3 * ((a ^ (-(5:ℝ)) : ℝ):ℂ) * (if μ=ν then (1/2:ℂ)*(-chargeSpin α β) else 0)

theorem secondSymPair_centered (hn : 2 < n) (a : ℝ) (ha : 0<a) (U : Config n) (x : Site n)
    (μ ν α β : Fin 4) (c : Fin 3) :
    centeredPolyAt a U x (secondSymPair μ ν α β c) =
      polyAt a U x (secondSymPair μ ν α β c) +
        algebraMap ℂ (Obs n) (((a ^ (-(5:ℝ)) : ℝ):ℂ) *
          (if μ=ν then -(1/2:ℂ)*(-chargeSpin α β) else 0)) := by
  simp only [secondSymPair,map_smul,map_add,second_contact hn _ ha]
  by_cases h : μ=ν
  · subst ν
    module
  · simp [h,Ne.symm h]

theorem secondSinglet_centered (hn : 2 < n) (a : ℝ) (ha : 0<a) (U : Config n) (x : Site n)
    (μ ν α β : Fin 4) :
    centeredPolyAt a U x (secondSinglet μ ν α β) = polyAt a U x (secondSinglet μ ν α β) +
      algebraMap ℂ (Obs n) (secondContact a μ ν α β) := by
  simp only [secondSinglet,secondContact,map_sum,secondSymPair_centered hn _ ha,Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  simp [Algebra.smul_def, ← map_mul, mul_assoc]
  have h3 : (algebraMap ℂ (Obs n)) (3:ℂ) = (3:Obs n) := map_ofNat _ 3
  rw [←h3,←map_mul]
  by_cases h : μ=ν <;> simp [h]

theorem gradSinglet_centered (hn : 2 < n) (a : ℝ) (ha : 0<a) (U : Config n) (x : Site n)
    (μ ν α β : Fin 4) :
    centeredPolyAt a U x (gradSinglet μ ν α β) = polyAt a U x (gradSinglet μ ν α β) +
      algebraMap ℂ (Obs n) (gradContact a μ ν α β) := by
  simp only [gradSinglet,gradContact,map_sum,grad_contact hn _ ha,Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  simp [Algebra.smul_def, ← map_mul, mul_assoc]
  have h3 : (algebraMap ℂ (Obs n)) (3:ℂ) = (3:Obs n) := map_ofNat _ 3
  rw [←h3,←map_mul]
  by_cases h : μ=ν <;> simp [h]

theorem fdfSinglet_no_contact (a : ℝ) (ha : 0<a) (U : Config n) (x : Site n)
    (ρ σ ξ ν μ : Fin 4) : centeredPolyAt a U x (fdfSinglet ρ σ ξ ν μ) =
      polyAt a U x (fdfSinglet ρ σ ξ ν μ) := by
  simp [fdfSinglet,fdf_no_contact _ ha]

theorem fllSinglet_no_contact (a : ℝ) (ha : 0<a) (U : Config n) (x : Site n)
    (ρ σ α β : Fin 4) : centeredPolyAt a U x (fllSinglet ρ σ α β) =
      polyAt a U x (fllSinglet ρ σ α β) := by
  simp only [fllSinglet,map_add,map_sub]
  repeat rw [fll_no_contact a ha _ _ _ _ _ _ _ _ _ (by decide)]

abbrev Plane := FilledWeightSevenHalves.Plane
abbrev ClosedJet := FilledWeightNineHalves.ClosedJet
abbrev FDFIndex := Plane × ClosedJet
abbrev FullFDFIndex := Plane × Fin 4 × Plane
abbrev SymPair := {p : Fin 4 × Fin 4 // p.1 ≤ p.2}
abbrev SecondIndex := SymPair × Fin 4 × Fin 4
abbrev GradSpin := Fin 4 × Fin 4
def gradCode (p : GradSpin) : ℕ := 4*p.1.val+p.2.val
abbrev GradIndex := {p : GradSpin × GradSpin // gradCode p.1 < gradCode p.2}
abbrev FLLIndex := Plane × SymPair
abbrev TopIndex := FDFIndex ⊕ SecondIndex ⊕ GradIndex ⊕ FLLIndex

theorem fdf_count : Fintype.card FDFIndex = 120 := by
  change Fintype.card (Plane × ClosedJet) = _
  rw [Fintype.card_prod,FilledWeightNineHalves.closedJet_count]
  decide
theorem sym_count : Fintype.card SymPair = 10 := by decide
theorem second_count : Fintype.card SecondIndex = 160 := by
  change Fintype.card (SymPair × Fin 4 × Fin 4) = _
  simp [Fintype.card_prod,sym_count]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem grad_count : Fintype.card GradIndex = 120 := by
  decide
theorem fll_count : Fintype.card FLLIndex = 60 := by
  change Fintype.card (Plane × SymPair) = _
  rw [Fintype.card_prod,sym_count]
  decide
theorem top_count : Fintype.card TopIndex = 460 := by
  change Fintype.card (FDFIndex ⊕ SecondIndex ⊕ GradIndex ⊕ FLLIndex) = _
  simp only [Fintype.card_sum,fdf_count,second_count,grad_count,fll_count]

def fdfCarrier (p : FullFDFIndex) : Raw :=
  fdfSinglet p.1.val.1 p.1.val.2 p.2.2.val.1 p.2.2.val.2 p.2.1

def topRaw (J : FDFIndex → FullFDFIndex → ℂ) : TopIndex → Raw
  | .inl p => ∑ q, J p q • fdfCarrier q
  | .inr (.inl p) => secondSinglet p.1.val.1 p.1.val.2 p.2.1 p.2.2
  | .inr (.inr (.inl p)) => gradSinglet p.val.1.1 p.val.2.1 p.val.1.2 p.val.2.2
  | .inr (.inr (.inr p)) => fllSinglet p.1.val.1 p.1.val.2 p.2.val.1 p.2.val.2

def topContact (a : ℝ) : TopIndex → ℂ
  | .inl _ => 0
  | .inr (.inl p) => secondContact a p.1.val.1 p.1.val.2 p.2.1 p.2.2
  | .inr (.inr (.inl p)) => gradContact a p.val.1.1 p.val.2.1 p.val.1.2 p.val.2.2
  | .inr (.inr (.inr _)) => 0

theorem top_centered (hn : 2<n) (a : ℝ) (ha : 0<a) (U : Config n) (x : Site n)
    (J : FDFIndex → FullFDFIndex → ℂ) (p : TopIndex) :
    centeredPolyAt a U x (topRaw J p) = polyAt a U x (topRaw J p) +
      algebraMap ℂ (Obs n) (topContact a p) := by
  rcases p with p|p|p|p
  · simp [topRaw,topContact,fdfCarrier,fdfSinglet_no_contact _ ha]
  · exact secondSinglet_centered hn a ha U x _ _ _ _
  · exact gradSinglet_centered hn a ha U x _ _ _ _
  · simp [topRaw,topContact,fllSinglet_no_contact _ ha]

#print axioms secondSymPair_centered
#print axioms secondSinglet_centered
#print axioms gradSinglet_centered
#print axioms fdfSinglet_no_contact
#print axioms fllSinglet_no_contact
#print axioms fdf_count
#print axioms sym_count
#print axioms second_count
#print axioms grad_count
#print axioms fll_count
#print axioms top_count
#print axioms top_centered
end LatticeGap.FilledWeightFive
end
