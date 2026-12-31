import B7ActualVariableSpinHistorySymbolAndPath432
import ActualOrdinaryCumulativeOccupiedHistory432

/-! Literal same old variable gauge-fold to spin-history reentry.
The original ordinary gauge predictor uses J; smooth spin uses
J−1 at that SAME physical step. The existing cumulative spin
source reads fine-to-coarse lists; earlier B7 pole/filter uses the
reverse coarse-to-fine order. This file identifies the exact two
finite conventions, not arbitrary same-width filters. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked.VariableHistory
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo

def actualSmoothStepFromGauge432 (s:ActualOrdinaryHistoryStep):ActualSmoothOccupiedStep :=
  ⟨s.L,s.hL,s.J-1⟩

def actualSmoothHistoryFromGauge432 (hs:List ActualOrdinaryHistoryStep):
    List ActualSmoothOccupiedStep :=
  hs.map actualSmoothStepFromGauge432

theorem actualSmoothHistoryFromGauge_width432
    (hs:List ActualOrdinaryHistoryStep):
    actualSmoothHistoryWidth (actualSmoothHistoryFromGauge432 hs)=actualSpinWidth hs.reverse := by
  induction hs using List.reverseRecOn with
  | nil=>rfl
  | append_single hs s ih=>
    rw [show actualSmoothHistoryFromGauge432 (hs++[s])=
      actualSmoothHistoryFromGauge432 hs++[actualSmoothStepFromGauge432 s] by
        simp [actualSmoothHistoryFromGauge432],
      actualSmoothHistoryWidth_appendStep,ih]
    simp [actualSpinWidth,actualSmoothStepFromGauge432,List.reverse_append,Nat.mul_comm]

theorem actualSmoothHistoryFromGauge_filter432
    (hs:List ActualOrdinaryHistoryStep)(q:HistMomentum):
    actualSmoothHistoryFilter (actualSmoothHistoryFromGauge432 hs) q=
      actualSpinHistoryFilter hs.reverse q := by
  induction hs using List.reverseRecOn with
  | nil=>rfl
  | append_single hs s ih=>
    rw [show actualSmoothHistoryFromGauge432 (hs++[s])=
      actualSmoothHistoryFromGauge432 hs++[actualSmoothStepFromGauge432 s] by
        simp [actualSmoothHistoryFromGauge432],
      actualSmoothHistoryFilter_appendStep,actualSmoothHistoryFromGauge_width432,ih]
    simp [List.reverse_append,actualSpinHistoryFilter,actualSmoothStepFromGauge432,
      actualSmoothHistoryScaleUp,mul_comm]

end Step17Source.Occupied.Marked.VariableHistory
