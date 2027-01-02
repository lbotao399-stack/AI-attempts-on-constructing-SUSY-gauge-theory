import SelectedSector.PhysicalDirections
import XuGap.VelocityCurl

/-! Expand the primitive mixed descendant on the physical label
space. In particular neither the conjugate argument nor the trace
subtraction in the mixed slot is absorbed into a fitted coefficient. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 2100000

variable {W : Type} [AddCommGroup W] [Module ℂ W]
    {Q bar : Fin 2 → Module.End ℂ W} {s : W} (J : Current Q bar s)

def Current.slotA (d : WeylPair) (i : Fin 2) (y : WeylPair) :=
  (-1/(2*J.cX)) • spinEval d (fun j => descentPhase • bar j (spinEval y (J.J i)))

def Current.mixedB (d : WeylPair) (i k : Fin 2) :=
  (1/2:ℂ) • (descentPhase • Q i (J.slotA d k d)) -
    (-1/(2*J.cX)) • spinEval d (fun j => actualCommonClassDeriv Q bar k j (spinEval d (J.J i)))

def Current.slotB (d z : WeylPair) (b : W) (i : Fin 2) (y : WeylPair) (k : Fin 2) :=
  dottedDet y z • altEntry b i k + dottedDet d y • J.mixedB d i k

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {L : Type} [Group L] [TopologicalSpace L]
    {Z : ContinuumSector S L (Bool × W)} {J} (N : Laws J Z.fields)

theorem Laws.slotA (d : WeylPair) (i : Fin 2) (y : WeylPair) :
    N.equiv Z ((N.fields Z).slotA d i y) = J.slotA d i y := by
  simp only [PointMultiplet.slotA,PointMultiplet.c₁,Current.slotA,HookFrame.q,HookFrame.j,
    PointMultiplet.rightHook,spinEval,LinearMap.add_apply,LinearMap.smul_apply,map_add,
    map_smul,N.bar_read,N.J_read,N.cX,smul_comm descentPhase]
  module

theorem Laws.mixedB (d : WeylPair) (i k : Fin 2) :
    N.equiv Z ((N.fields Z).mixedB d i k) = J.mixedB d i k := by
  simp only [PointMultiplet.mixedB,PointMultiplet.c₁,Current.mixedB,HookFrame.p,HookFrame.j,
    PointMultiplet.rightHook,spinEval,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_sub,
    map_smul,N.charge_read,N.slotA,N.derivative_read,N.J_read,N.cX]
  module

theorem Laws.slotB (d z : WeylPair) (b : N.Space Z) (i : Fin 2) (y : WeylPair) (k : Fin 2) :
    N.equiv Z ((N.fields Z).slotB d z b i y k) =
      J.slotB d z (N.equiv Z b) i y k := by
  simp only [PointMultiplet.slotB,Current.slotB,map_add,map_smul,N.mixedB]
  unfold altEntry
  split_ifs <;> simp

#print axioms XuGap.SelectedSector.Current.slotA
#print axioms XuGap.SelectedSector.Current.mixedB
#print axioms XuGap.SelectedSector.Current.slotB
#print axioms XuGap.SelectedSector.Laws.slotA
#print axioms XuGap.SelectedSector.Laws.mixedB
#print axioms XuGap.SelectedSector.Laws.slotB
end XuGap.SelectedSector
