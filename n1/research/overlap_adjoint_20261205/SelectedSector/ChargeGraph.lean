import SelectedSector.GraphCut
import SelectedSector.ChargeSquare

/-! Closure of each complex charge, its conjugate and the Hermitian
sum on the same smooth domain, with equality of adjoint graphs. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000


variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H} {d e : ℝ}
variable {ι L : Type} [Group L] [TopologicalSpace L] [CompleteSpace H]
    (Z : ContinuumSector S L ι)

def chiral (u : WeylPair) : CoreField S.resolution.smooth where
  act := Z.coreQ u
  back := Z.coreBar u
  formal := Z.core_pair u

def hermitian (u : WeylPair) : CoreField S.resolution.smooth where
  act := Z.coreQ u + Z.coreBar u
  back := Z.coreQ u + Z.coreBar u
  formal x y := by
    simp only [LinearMap.add_apply,Submodule.coe_add,inner_add_left,inner_add_right]
    rw [add_comm]
    exact congrArg₂ (· + ·) ((chiral Z u).reverse.formal x y) ((chiral Z u).formal x y)

theorem chiral_cut (u : WeylPair) (he : 0 ≤ e) (v : S.resolution.smooth) :
    S.cut e ((chiral Z u).act v:H) = ((chiral Z u).act (Z.energy.core he v):H) := by
  simp only [chiral,ContinuumSector.coreQ,spinEval,LinearMap.add_apply,
    LinearMap.smul_apply,Submodule.coe_add,Submodule.coe_smul,map_add,map_smul,
    actualPresectorQ_cut S _ Z.energy _ he]

theorem antichiral_cut (u : WeylPair) (he : 0 ≤ e) (v : S.resolution.smooth) :
    S.cut e ((chiral Z u).back v:H) = ((chiral Z u).back (Z.energy.core he v):H) := by
  simp only [chiral,ContinuumSector.coreBar,spinEval,LinearMap.add_apply,
    LinearMap.smul_apply,Submodule.coe_add,Submodule.coe_smul,map_add,map_smul,
    actualPresectorBar_cut S _ Z.energy _ he]

theorem charge_adjoint (u : WeylPair) (x y : H) :
    ((chiral Z u).closure S.resolution.dense).Dual x y ↔
      ((chiral Z u).reverse.closure S.resolution.dense).Rel x y :=
  adjoint_graph Z.energy (chiral Z u) (fun h => chiral_cut Z u h)
    (fun h => antichiral_cut Z u h)

theorem reverse_adjoint (u : WeylPair) (x y : H) :
    ((chiral Z u).reverse.closure S.resolution.dense).Dual x y ↔
      ((chiral Z u).closure S.resolution.dense).Rel x y :=
  adjoint_graph Z.energy (chiral Z u).reverse (fun h => antichiral_cut Z u h)
    (fun h => chiral_cut Z u h)

theorem charge_selfadjoint (u : WeylPair) (x y : H) :
    ((hermitian Z u).closure S.resolution.dense).Dual x y ↔
      ((hermitian Z u).closure S.resolution.dense).Rel x y :=
  adjoint_graph Z.energy (hermitian Z u) (fun h => real_charge_cut Z h u)
    (fun h => real_charge_cut Z h u)

theorem charge_graph (u : WeylPair) (x y : H) :
    ((hermitian Z u).closure S.resolution.dense).Rel x y ↔
      ∀ {e : ℝ}, 0 ≤ e → Z.spinBandQ e u x + Z.spinBandBar e u x = S.cut e y := by
  constructor
  · intro h e he
    rw [(Z.spin_on u he x).1,(Z.spin_on u he x).2]
    exact graph_cut Z.energy (hermitian Z u) (fun h => real_charge_cut Z h u) h he
  intro h
  apply FieldGraph.limit_pair _ (S.cut_tendsto x) (S.cut_tendsto y)
  intro n
  have he := Nat.cast_nonneg (α:=ℝ) n
  rw [←h he,(Z.spin_on u he x).1,(Z.spin_on u he x).2]
  exact (hermitian Z u).closure_act _ (Z.energy.core he x)

#print axioms XuGap.SelectedSector.chiral
#print axioms XuGap.SelectedSector.hermitian
#print axioms XuGap.SelectedSector.chiral_cut
#print axioms XuGap.SelectedSector.antichiral_cut
#print axioms XuGap.SelectedSector.charge_adjoint
#print axioms XuGap.SelectedSector.reverse_adjoint
#print axioms XuGap.SelectedSector.charge_selfadjoint
#print axioms XuGap.SelectedSector.charge_graph
end XuGap.SelectedSector
