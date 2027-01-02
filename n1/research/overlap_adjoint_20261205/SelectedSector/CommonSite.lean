import SelectedSector.PullSite
import SelectedSector.PhysicalDirections
import SelectedSector.Aligned

/-! Two-site Ward data on the original labels. The actual finite
spectator move is used on both sides of the faithful equivalence.
No single-site Ward data or selected action are supplied. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 2100000

open NativeOriginalFreeSpectator947
variable {W I : Type} [AddCommGroup W] [Module ℂ W]
    {Q bar : Fin 2 → Module.End ℂ W} {s : W} {J : Current Q bar s}
    {P : Module.End ℂ W} {T : SiteData I W}

def commonCharge (Q bar : Fin 2 → Module.End ℂ W) (b : Bool) (j : Fin 2) :=
  descentPhase • (if b then bar j else Q j)

def commonVector (Q bar : Fin 2 → Module.End ℂ W) (w : Momentum) : Module.End ℂ W :=
  ∑ j, (w j:ℂ) • pauliRead j (fun k => actualCommonClassDeriv Q bar k.1 k.2)

theorem commonVector.apply (w : Momentum) (v : W) :
    commonVector Q bar w v =
      ∑ j, (w j:ℂ) • pauliRead j (fun k => actualCommonClassDeriv Q bar k.1 k.2 v) := by
  let u : Module.End ℂ W →ₗ[ℂ] W := LinearMap.applyₗ (R:=ℂ) v
  change u (commonVector Q bar w) = _
  simp only [commonVector,map_sum,map_smul,pauliRead_map]
  rfl

structure CommonSite (J : Current Q bar s) (P : Module.End ℂ W) (T : SiteData I W) where
  pos : T.positionLaw (fun j => commonVector Q bar (euclidAxis j))
  detects : ∀ v w, (∀ i, atUnit T (J.π false J.one) i v = atUnit T (J.π false J.one) i w) → v = w
  move : Bool → Fin 2 → I → ProbeIndex I
  pair : ∀ b j i x, separatedAt (T.radius i) x → ∀ v w,
    Finsupp.linearCombination ℂ (fun k => T.obs k x) (move b j i) v w =
      T.obs i x (commonCharge Q bar b j v) w +
        T.obs i x (P v) (commonCharge Q bar b j w)

def CommonSite.tests (u : CommonSite J P T) : Separated (ProbeIndex I) W :=
  freeProbeEval (atUnit T (J.π false J.one)) u.detects

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {L : Type} [Group L] [TopologicalSpace L]
    {Z : ContinuumSector S L (Bool × W)} (N : Laws J Z.fields)

theorem Laws.vector (v : N.Space Z) (x : Momentum) :
    N.equiv Z ((N.fields Z).vectorEnd x v) = commonVector Q bar x (N.equiv Z v) := by
  rw [PointMultiplet.vectorEnd_apply,commonVector.apply]
  simp only [PointMultiplet.vector,map_sum,map_smul,N.pauli,N.derivative_read]

theorem Laws.charge (b : Bool) (j : Fin 2) (v : N.Space Z) :
    N.equiv Z (originalCharge (F:=N.fields Z) b j v) = commonCharge Q bar b j (N.equiv Z v) := by
  cases b
  · exact N.charge_read j v
  · exact N.bar_read j v

#print axioms XuGap.SelectedSector.commonCharge
#print axioms XuGap.SelectedSector.commonVector
#print axioms XuGap.SelectedSector.commonVector.apply
#print axioms XuGap.SelectedSector.CommonSite
#print axioms XuGap.SelectedSector.CommonSite.tests
#print axioms XuGap.SelectedSector.Laws.vector
#print axioms XuGap.SelectedSector.Laws.charge
end XuGap.SelectedSector
