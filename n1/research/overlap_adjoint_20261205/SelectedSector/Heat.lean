import SelectedSector.CommonMotion
import SelectedSector.GroupUnit
import XuGap.OriginalRNPhysicalAllSeedCharges851
import XuGap.OriginalRNPhysicalLorentzSequence851

/-! Original data before selection. The common carrier may have a
nontrivial vacuum projection. No selected representation, approximate
identity, termwise spectral reads or selected invariance is requested. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000

open NativeSchwartz
variable {H W L I J Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
    [MeasurableSpace Λ]
    {S : JointSpectrum H} {F : ContinuumFields S.resolution (Bool × W)}
    {C : Common S F Λ}

structure Heat (F : ContinuumFields S.resolution (Bool × W)) (L I J : Type)
    [Group L] [TopologicalSpace L] where
  P : ActualOriginalPoincareFiber (L:=L) S
  a : L →* Module.End ℂ W
  z : L
  bare : ActualPrimaryBareFiber F P a z
  fixed : ∀ g v, S.cut 0 v = v → P.W g v = v
  g : I → L
  dense : DenseRange g
  momentum : Continuous P.G
  position : Continuous (fun u : L × Momentum => P.P u.1 u.2)
  push : ∀ f : SpaceTest, Continuous (fun l => actualShapePush (P.P l) f)
  M : Bool × W → OriginalU06HeatFamily851 S
  b : J → Bool × W
  smear : ∀ i f, (F.smear i f).act = originalU06ActualSmear851 (M i) f
  span : ∀ i, ∃ Z : Finset J, ∃ c : J → ℂ, ∀ u v : S.resolution.smooth,
    (F.form i).read 0 u v = ∑ j ∈ Z, c j * (F.form (b j)).read 0 u v
  label : ∀ i : Bool × W, ∃ Z : Finset J, ∃ c : L → J → ℂ,
    (∀ j ∈ Z, Continuous (fun l => c l j)) ∧ ∀ l f,
      (F.smear (i.1,a l i.2) f).act = ∑ j ∈ Z, c l j • (F.smear (b j) f).act

variable (D : Heat F L I J) (C : Common S F Λ)

theorem Heat.central (l : L) (U : Set Λ) (hU : MeasurableSet U) :
    Commute (C.p U) (D.P.W l : H →L[ℂ] H) := C.lorentz D.bare l (D.fixed l) U hU

include D in
theorem Heat.generators (j : Fin 4) : IsTranslationGenerator S j (F.susy.P j) :=
  common_generators D.bare j

def Heat.charges : ℕ → H →L[ℂ] H :=
  originalRNPhysicalChargeSeed851 (D.generators 0) (fun _ => F.grade.sign)

theorem Heat.charges_comm (T : ActualOperators8Labels F) (n : ℕ) (U : Set Λ)
    (hU : MeasurableSet U) : Commute (C.p U) (D.charges n) :=
  originalRNPhysicalChargeSeed_center851 C.p C.P C.total C.ground C.move (D.generators 0) T
    (fun _ => F.grade.sign) (fun _ => C.central_grade) n U hU

variable [MeasurableSpace L] [IsTopologicalGroup L] [BorelSpace L] [LocallyCompactSpace L]
    [T2Space L] [SecondCountableTopology L]

theorem Heat.unit :
    ∃ A : ℕ → H →L[ℂ] H,
      (∀ n U, MeasurableSet U → Commute (C.p U) (A n)) ∧
      (∀ n, Continuous (fun l => (D.P.W l : H →L[ℂ] H) * A n)) ∧
      (∀ n, ‖A n‖ ≤ 1) ∧
      (∀ v, Tendsto (fun n => A n v) atTop (𝓝 v)) ∧
      (∀ l n, (D.P.W l : H →L[ℂ] H) * A n * S.cut 0 = S.cut 0) := by
  obtain ⟨A,hb,ht,hc,hf,hx⟩ := groupMean_sequence D.P
  refine ⟨A,fun n U hU => hx n _ (fun g => D.central C g U hU),hc,hb,ht,?_⟩
  intro l n
  apply ContinuousLinearMap.ext
  intro v
  have h (g : L) := D.fixed g (S.cut 0 v) ((S.cut_band 0).idem v)
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,hf n _ h]
  exact h l

#print axioms XuGap.SelectedSector.Heat
#print axioms XuGap.SelectedSector.Heat.central
#print axioms XuGap.SelectedSector.Heat.generators
#print axioms XuGap.SelectedSector.Heat.charges
#print axioms XuGap.SelectedSector.Heat.charges_comm
#print axioms XuGap.SelectedSector.Heat.unit
end XuGap.SelectedSector
