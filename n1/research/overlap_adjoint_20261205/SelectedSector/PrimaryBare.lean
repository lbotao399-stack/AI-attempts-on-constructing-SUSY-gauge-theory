import SelectedSector.PrimaryWords
import SelectedSector.Heat

/-! The primary observations now provide the full physical bare
carrier with its original compact translation and Lorentz action. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000


open NativeSchwartz
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {S : JointSpectrum H}
variable [CompleteSpace H]
variable {V : Type} [AddCommGroup V] [Module ℂ V] {D : Variations S V}

variable {W L J : Type} [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
variable (R : Primary D W L J)
variable [Countable J]

theorem Primary.bare : ActualPrimaryBareFiber R.fields R.P R.a R.z where
  fixedTranslation x := S.fixed_of_ground R.ground (splitPosition x)
  fixedLorentz g := R.fixed g R.Ω R.ground
  generator j := (R.generator j).derivative
  central := R.center
  centralPosition := R.trivial
  centralSmear i f _ := central_label (R.parity i) f
  translateAtom := R.translates
  transformAtom g i f _ := (R.spin g i).smear f
  oddSmear := actualRNGeneratedOddWitness R.fields R.total R.oddVector

variable {I : Type}

structure Parameter (P : ActualOriginalPoincareFiber (L:=L) S) (I : Type) where
  g : I → L
  dense : DenseRange g
  momentum : Continuous P.G
  position : Continuous (fun u : L × Momentum => P.P u.1 u.2)
  push : ∀ f : SpaceTest, Continuous (fun l => actualShapePush (P.P l) f)

def Primary.heat (T : Parameter R.P I) : Heat R.fields L I J where
  P := R.P
  a := R.a
  z := R.z
  bare := R.bare
  fixed := R.fixed
  g := T.g
  dense := T.dense
  momentum := T.momentum
  position := T.position
  push := T.push
  M := R.M
  b := R.b
  smear _ _ := rfl
  span i := by
    obtain ⟨Z,c,h⟩ := R.basis i
    refine ⟨Z,c,fun u v => ?_⟩
    change originalU06Read851 (R.M i) 0 u v =
      ∑ j ∈ Z, c j * originalU06Read851 (R.M (R.b j)) 0 u v
    simp only [originalU06Read_zero851]
    exact h.combo u v
  label i := by
    obtain ⟨Z,c,h,hc⟩ := R.orbit i
    exact ⟨Z,c,h,fun l f => (hc l).combine_smear f⟩

#print axioms XuGap.SelectedSector.Primary.bare
#print axioms XuGap.SelectedSector.Parameter
#print axioms XuGap.SelectedSector.Primary.heat
end XuGap.SelectedSector
