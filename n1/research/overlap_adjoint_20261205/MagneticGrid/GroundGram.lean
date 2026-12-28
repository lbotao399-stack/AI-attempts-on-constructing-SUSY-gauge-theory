import ReflectedGram

/-!
# Six preferred columns and two opposite columns in the original spin slots
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Set Matrix
open scoped Matrix.L2OpNorm
open XuGap.NativePTransitions947 XuGap.NativePSU2947
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.ActualFiniteSU2OverlapU01 (Site Config SU2 coord advance fundamental colorBasis)
open XuGap.ActualU1AdjointAlgebraU01
open XuGap.MagneticSpin947 (Spin)
open scoped ComplexConjugate
open XuGap.MagneticMixedDerivatives947 (magneticC cov pD)
open XuGap.MagneticPhysicalSeam947 (phase)
open XuGap.MagneticNegativeFlux947 (negativeC negativePhase)

open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin)
open XuGap.MagneticSpin947 (gamma)
open XuGap.MagneticGroundCover947 XuGap.MagneticGroundNull947 XuGap.MagneticGroundFrameActual947
open XuGap.MagneticDiracAnticommutator947 (D)
open XuGap.MagneticNegativeFlux947 (negativeD)
open XuGap.NativeGridStep947 (nativeSample)
open XuGap.NativeGridCells947 (corner)
open XuGap.NativeGridChargedGram947
variable {n : ℕ}

def unitSpin (j : Fin 4) : Spin := EuclideanSpace.single j 1
def startAxis (j : Fin 2) : Fin 4 := ![0,3] j
def otherAxis (j : Fin 2) : Fin 4 := ![1,2] j

abbrev Preferred := Residue ⊕ Residue ⊕ Fin 2

def preferred : Preferred → Vec → Fiber
  | .inl r => positiveColumn r
  | .inr (.inl r) => negativeColumn r
  | .inr (.inr j) => neutralColumn (unitSpin (startAxis j))

def oppositeColumn (j : Fin 2) := neutralColumn (unitSpin (otherAxis j))

theorem neutral_gram [NeZero n] (i j : Fin 4) :
    ⟪sample n (neutralColumn (unitSpin i)),sample n (neutralColumn (unitSpin j))⟫_ℂ =
      if i=j then 1 else 0 := by
  have h : ⟪unitSpin i,unitSpin j⟫_ℂ = if i=j then 1 else 0 := by
    simp [unitSpin,EuclideanSpace.inner_single_left,eq_comm]
  rw [corner_gram]
  simp only [neutralColumn,colored,tint_inner,neutral_unit,one_mul,h,Finset.sum_const,
    Finset.card_univ,show Fintype.card (Site n) = n^4 by simp [Site]; ring]
  have hn : (n:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  rw [nsmul_eq_mul,Complex.real_smul]
  push_cast
  field_simp
  split <;> ring

theorem disjoint_color (f g : Vec → Spin) {a b : Fin 3 → ℂ}
    (h : (∑ j, star (a j) * b j) = 0) :
    ⟪sample n (colored a f),sample n (colored b g)⟫_ℂ = 0 := by
  rw [corner_gram]
  simp only [colored,tint_inner,h,zero_mul,smul_zero,Finset.sum_const_zero]

theorem mixed_charge (p q : Residue) :
    ⟪sample n (positiveColumn p),sample n (negativeColumn q)⟫_ℂ = 0 := by
  apply disjoint_color
  rw [upper,lowerColor,color_isometry]
  simp

theorem mixed_positive (p : Residue) (v : Spin) :
    ⟪sample n (positiveColumn p),sample n (neutralColumn v)⟫_ℂ = 0 := by
  apply disjoint_color
  rw [upper,neutral_inner]
  simp

theorem mixed_negative (p : Residue) (v : Spin) :
    ⟪sample n (negativeColumn p),sample n (neutralColumn v)⟫_ℂ = 0 := by
  apply disjoint_color
  rw [lowerColor,neutral_inner]
  simp

theorem swapped {v w : Fields n} (h : ⟪v,w⟫_ℂ = 0) : ⟪w,v⟫_ℂ = 0 := by
  rw [←inner_conj_symm,h,map_zero]

theorem preferred_gram (i j : Preferred) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) [NeZero n],
      ‖(if i=j then (1:ℂ) else 0) - ⟪sample n (preferred i),sample n (preferred j)⟫_ℂ‖ ≤
        C/(n:ℝ) := by
  rcases i with i|i|i <;> rcases j with j|j|j
  · simpa [preferred] using positive_gram i j
  · refine ⟨0,le_rfl,fun n _ => ?_⟩
    rw [preferred,preferred,mixed_charge]
    simp
  · refine ⟨0,le_rfl,fun n _ => ?_⟩
    rw [preferred,preferred,mixed_positive]
    simp
  · refine ⟨0,le_rfl,fun n _ => ?_⟩
    simp [preferred,swapped (mixed_charge j i (n:=n))]
  · simpa [preferred] using negative_gram i j
  · refine ⟨0,le_rfl,fun n _ => ?_⟩
    rw [preferred,preferred,mixed_negative]
    simp
  · refine ⟨0,le_rfl,fun n _ => ?_⟩
    simp [preferred,swapped (mixed_positive j _ (n:=n))]
  · refine ⟨0,le_rfl,fun n _ => ?_⟩
    simp [preferred,swapped (mixed_negative j _ (n:=n))]
  · refine ⟨0,le_rfl,fun n _ => ?_⟩
    have e : startAxis i = startAxis j ↔ i=j := by fin_cases i <;> fin_cases j <;> decide
    rw [preferred,preferred,neutral_gram]
    simp [e]

theorem opposite_gram (i j : Fin 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) [NeZero n],
      ‖(if i=j then (1:ℂ) else 0) - ⟪sample n (oppositeColumn i),sample n (oppositeColumn j)⟫_ℂ‖ ≤
        C/(n:ℝ) := by
  refine ⟨0,le_rfl,fun n _ => ?_⟩
  have e : otherAxis i = otherAxis j ↔ i=j := by fin_cases i <;> fin_cases j <;> decide
  rw [oppositeColumn,oppositeColumn,neutral_gram]
  simp [e]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.neutral_gram
#print axioms XuGap.MagneticGrid.disjoint_color
#print axioms XuGap.MagneticGrid.mixed_charge
#print axioms XuGap.MagneticGrid.mixed_positive
#print axioms XuGap.MagneticGrid.mixed_negative
#print axioms XuGap.MagneticGrid.swapped
#print axioms XuGap.MagneticGrid.preferred_gram
#print axioms XuGap.MagneticGrid.opposite_gram
