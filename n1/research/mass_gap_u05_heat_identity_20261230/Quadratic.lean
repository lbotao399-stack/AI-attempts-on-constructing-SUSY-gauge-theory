import ThermalWords.PairBlock

/-! The spin-pair charges generate the two opposite shears. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open XuGap.ActualFiniteSU2OverlapU01
open TwistedVacuum PairedWords
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} {A : Type} [NormedRing A] [NormedAlgebra ℂ A]
variable (F : Fermions (Slot n) A)
open XuGap.ActualU2SpinReality
variable {H : Op n}
variable {x y : Slot n → A} {d : ℂ}

theorem bracket_zero (h : ∀ i j, ac (x i) (x j) = 0) (i : Slot n) :
    bracket (x i) (pairAll x) = 0 := by
  simp [pairAll,pairBlock,map_sum,bracket_two,h]

theorem pair_bracket (h : ∀ i j, ac (x i) (y j) = d • charge i j • (1:A))
    (i : Slot n) (p : Site n) (c : Fin 3) :
    bracket (x i) (pairBlock y p c) =
      if i.1 = p ∧ i.2.2 = c then d • y i else 0 := by
  rcases i with ⟨q,a,b⟩
  rw [pairBlock,map_sub,bracket_two,bracket_two,h,h,h,h]
  by_cases t : q = p ∧ b = c
  · obtain ⟨rfl,rfl⟩ := t
    rw [charge, XuGap.OriginalMeasure.charge_entries]
    have at2 (a b c e : ℂ) : ![a,b,c,e] (2 : Fin 4) = c := rfl
    have at3 (a b c e : ℂ) : ![a,b,c,e] (3 : Fin 4) = e := rfl
    fin_cases a <;> norm_num [liftSpin,smul_mul_assoc,mul_smul_comm,at2,at3] <;> rfl
  · simp [charge,liftSpin,t]

theorem paired_bracket (h : ∀ i j, ac (x i) (y j) = d • charge i j • (1:A))
    (i : Slot n) : bracket (x i) (pairAll y) = d • y i := by
  simp [pairAll,map_sum,pair_bracket h,ite_and]

variable [NeZero n]

theorem ac_YX (h : Filled F occupation) (i j : Slot n) :
    ac (surplus F i) (col F false j) = (-1:ℂ) • charge i j • (1:A) := by
  have e : charge j i = -charge i j := by
    simpa using congrArg (fun m : Op n => m i j) (charge_transpose (n := n))
  rw [ac,add_comm,← ac,ac_XY F h,e,neg_smul,neg_one_smul]

#print axioms ThermalWords.bracket_zero
#print axioms ThermalWords.pair_bracket
#print axioms ThermalWords.paired_bracket
#print axioms ThermalWords.ac_YX

end ThermalWords
end
