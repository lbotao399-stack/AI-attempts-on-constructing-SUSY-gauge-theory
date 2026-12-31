import ThermalWords.Neighborhood

/-! A Wilson block sees only its incident links, and vanishes between non-neighbors. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} [NeZero n] {P Q : Config n → Obs n} {B C : ℝ}
open XuGap.ActualU2GaugeMass XuGap.ActualU1GaugeContinuityU01
open TwistedVacuum PairedWords
variable {u m β : ℝ} {U : Config n}
variable {L : Config n → ℝ} {f g : Config n → ℂ} {β' t : ℝ}
open XuGap.ActualU1SourceWellDefinedU01
variable {d k : ℕ} {x y : Site n} {V : Config n}

theorem outside (U : Config n) (h : ¬ oneHop x y) :
    siteBlock x y (wilsonH U) = 0 := by
  rw [← mixed_A,block_formula,if_neg (fun e => h (Or.inl e)),smul_zero,zero_add]
  apply Finset.sum_eq_zero
  intro μ _
  rw [TwistedVacuum.segment,if_neg (fun e => h (Or.inr ⟨μ,Or.inl e⟩)),
    if_neg (fun e => h (Or.inr ⟨μ,Or.inr e⟩)),add_zero]

theorem incident (h : sameBall (d+1) x U V) (y : Site n) :
    siteBlock x y (wilsonH U) = siteBlock x y (wilsonH V) := by
  rw [← mixed_A,← mixed_A V,block_formula,block_formula]
  refine congrArg₂ (· + ·) rfl ?_
  refine Finset.sum_congr rfl fun μ _ => ?_
  have a : dressed ∅ U μ x = dressed ∅ V μ x := by
    simp only [dressed,Finset.not_mem_empty,ite_false,h.here μ]
  rw [TwistedVacuum.segment,TwistedVacuum.segment,a]
  by_cases e : x = advance y μ
  · have b := (h.step (Or.inr ⟨μ,Or.inr e⟩)).here μ
    simp only [dressed,Finset.not_mem_empty,ite_false,b]
  · rw [if_neg e,if_neg e]

theorem first_row (h : sameBall (d+1) x U V) (a : Fin 4 × Fin 3) (r : Slot n) :
    wilsonH U (x,a) r = wilsonH V (x,a) r :=
  congrFun (congrFun (incident h r.1) a) r.2

theorem single_step (U : Config n) (a : Fin 4 × Fin 3) (r : Slot n)
    (h : ¬ oneHop x r.1) : wilsonH U (x,a) r = 0 :=
  congrFun (congrFun (outside U h) a) r.2

#print axioms ThermalWords.outside
#print axioms ThermalWords.incident
#print axioms ThermalWords.first_row
#print axioms ThermalWords.single_step

end ThermalWords
end
