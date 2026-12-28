import XuGap.ActualShiftedPairOfCore
import XuGap.SpinSymbol
noncomputable section
open Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : JointSpectrum H) (G : Superalgebra T.resolution.smooth)

theorem actualGenerator_unique {j : Fin 4} {A B : Module.End ℂ T.resolution.smooth}
    (ha : IsTranslationGenerator T j A) (hb : IsTranslationGenerator T j B) : A=B := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  apply tendsto_nhds_unique (T.cut_tendsto (A x:H))
  apply (T.cut_tendsto (B x:H)).congr'
  refine Eventually.of_forall fun n => ?_
  change T.cut n (B x:H)=T.cut n (A x:H)
  rw [ha n (Nat.cast_nonneg n),hb n (Nat.cast_nonneg n)]

theorem actualSuperalgebra_energy (hP : ∀ j, IsTranslationGenerator T j (G.P j)) :
    G.P 0=actualEnergyGenerator T :=
  actualGenerator_unique T (hP 0) (actualEnergyTranslationGenerator T)

theorem actualSuperalgebra_shiftEnergy (hP : ∀ j, IsTranslationGenerator T j (G.P j)) :
    G.shiftEnergy=actualN T := by
  unfold Superalgebra.shiftEnergy actualN
  rw [actualSuperalgebra_energy T G hP]

omit [CompleteSpace H] in
theorem actualSuperalgebra_spin_rep (hP : ∀ j, IsTranslationGenerator T j (G.P j))
    (E : ℝ) (he : 0≤E) (z : ℂ) :
    CutRep T E (G.spinP z) (cutSpinSymbol E z) := by
  have h (j : Fin 4) : CutRep T E (G.P j) (momentumSymbol j E) :=
    ⟨momentum_bounded _ _,hP j E he⟩
  exact ((((h 0).plus (h 3)).plus (((h 1).minus ((h 2).scale Complex.I)).scale (conj z))).plus
    (((h 1).plus ((h 2).scale Complex.I)).scale z)).plus (((h 0).minus (h 3)).scale (z*conj z))

theorem actualSuperalgebra_spin_order (hP : ∀ j, IsTranslationGenerator T j (G.P j)) (z : ℂ) :
    OrderOne (actualN T) (G.spin z) := by
  rw [← actualSuperalgebra_shiftEnergy T G hP]
  exact G.spin_order z

theorem actualSuperalgebra_spin_energy_commute (hP : ∀ j, IsTranslationGenerator T j (G.P j)) (z : ℂ) :
    Commute (actualN T) (G.spin z) := by
  rw [← actualSuperalgebra_shiftEnergy T G hP]
  exact G.spin_shift z

#print axioms XuGap.actualGenerator_unique
#print axioms XuGap.actualSuperalgebra_energy
#print axioms XuGap.actualSuperalgebra_shiftEnergy
#print axioms XuGap.actualSuperalgebra_spin_rep
#print axioms XuGap.actualSuperalgebra_spin_order
#print axioms XuGap.actualSuperalgebra_spin_energy_commute
end XuGap
