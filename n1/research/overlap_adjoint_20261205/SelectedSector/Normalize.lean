import SelectedSector.CommonWard
import SelectedSector.FaithfulSpin
import XuGap.ActualTaggedCommonNormalizedChart
import XuGap.NativeOriginalE4ActualSourcePacket948

/-! Full normalization on the faithful chart from the transferred
identity. No separate choice of signed stress, field dagger, or weak
finite-energy translation limit. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 2200000

open NativeSchwartz
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H}
variable {W L : Type} [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
variable {Q bar : Fin 2 → Module.End ℂ W} {s : W} {J : Current Q bar s}
    (Z : ContinuumSector S L (Bool × W)) (N : Laws J Z.fields)

theorem Laws.derivative_read (i j : Fin 2) (v : N.Space Z) :
    N.equiv Z ((N.fields Z).deriv i j v) = actualCommonClassDeriv Q bar i j (N.equiv Z v) :=
  actualTaggedCommonEquiv_deriv Z N.tags.K N.anchors N.tags.R N.tags.read N.tags.parity
    J.π N.faithful.total N.faithful.proj N.faithful.detect Q bar N.tags.hq N.tags.hb i j v

theorem Laws.fz : fzStress (N.fields Z) 2 = actualPullSpinStress (N.equiv Z) J.stress :=
  actualCommonFullStress_identify Z N.tags.K N.anchors (N.equiv Z)
    (fun i => descentPhase • Q i) (fun i => descentPhase • bar i)
    (actualCommonClassDeriv Q bar) J.J (N.charge_read (Z:=Z)) (N.bar_read (Z:=Z))
    (N.derivative_read Z) (N.J_read Z) J.stress (by norm_num) J.stress_blocks

theorem Laws.match_source (j : HookIdx) : (N.chart Z).represents (J.source j)
    (upperStress (fzStress (N.fields Z) 2) j 0) :=
  actualFZStress_originalMatch Z N.tags.K N.anchors N.closure (N.equiv Z) (N.read Z)
    J.stress (N.fz Z) j 0

theorem Laws.measured (i : Bool × W) (f : SpaceTest) (j : HookIdx) (n : ℕ) :
    (N.chart Z).measuredStress (fzStress (N.fields Z) 2) i f j ((n+1:ℕ):ℝ) =
      probeWord (Z.fields.smear i f).act (Z.fields.raisedP j) + J.defect Z.fields j n i f := by
  rw [Nat.cast_add,Nat.cast_one,MultipletChart.measuredStress,MultipletChart.stressTwo,
    ←(N.chart Z).match_onHooks (N.match_source Z j) (fixedProfile_compact (by simp : 1 ≤ (n:ℝ)+1))]
  rw [Current.defect,Current.difference,Current.wall,map_sub,add_sub_cancel]

theorem Laws.limit (h : J.calibrated Z.fields) :
    (N.chart Z).translationLimit (fzStress (N.fields Z) 2) := by
  intro i f hf j d hd x y
  obtain ⟨m,hm⟩ := eventually_atTop.1 (J.late h i f hf)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (m+1)] with n hn
  obtain ⟨t,rfl⟩ : ∃ t : ℕ, n = t+1 := ⟨n-1,by omega⟩
  rw [N.measured,hm t (by omega) j,add_zero]

theorem Laws.normalization (h : J.calibrated Z.fields) :
    StressNormalization (N.chart Z) (fzStress (N.fields Z) 2) :=
  ⟨fun x y f => fz_even (N.fields Z) 2 f x y,
    actualFZStress_nativeConservation Z N.tags.K N.anchors 2,N.limit Z h⟩

def Laws.packet : NativeE4SourcePacket (N.chart Z)
    (nativeE1TensorLabel Z N.tags.K N.anchors (N.equiv Z)) :=
  nativeE4ActualSourcePacket Z N.tags.K N.anchors N.closure (N.equiv Z) (N.read Z)
    J.M N.star N.tags.parity

theorem Laws.normalized (h : J.calibrated Z.fields) :
    ActualNormalizedChart (N.chart Z) 2 (N.packet Z).E1.dagger :=
  actualFaithfulNormalizedChart Z N.tags.K N.anchors N.closure (by norm_num)
    (actualCommonFieldDagger Z N.tags.K N.anchors (N.equiv Z) J.M (N.read Z) N.star)
    (N.normalization Z h)

#print axioms XuGap.SelectedSector.Laws.derivative_read
#print axioms XuGap.SelectedSector.Laws.fz
#print axioms XuGap.SelectedSector.Laws.match_source
#print axioms XuGap.SelectedSector.Laws.measured
#print axioms XuGap.SelectedSector.Laws.limit
#print axioms XuGap.SelectedSector.Laws.normalization
#print axioms XuGap.SelectedSector.Laws.packet
#print axioms XuGap.SelectedSector.Laws.normalized
end XuGap.SelectedSector
