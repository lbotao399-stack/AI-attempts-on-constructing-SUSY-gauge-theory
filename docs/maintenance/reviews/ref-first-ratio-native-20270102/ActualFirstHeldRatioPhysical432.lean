import ActualSelectedRatioOccurrence432
import Step05ActualFirstCompoundWindowsNativeReindex432

/-! Actual first ratio on same full Gram and full selected
window list, Used endpoint embedding only. Immutable
physical label and retained ordered internals. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualSelectedGramWindowBinding851 XuGap.ActualPhysicalWindowResidual851
  XuGap.ActualSelectedWindowMean851
open Matrix
open scoped Classical BigOperators Matrix
variable {N:ℕ+}{I R:Type}[Fintype I][DecidableEq I][Fintype R]
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable (A:ActualFirstHeldPhysicalCoordinates N I R)
local notation "G" => Link (N*2).val×Fin 3
local notation "Used" => A.used
local notation "Qfull" => fullSelectedGram A.w A.rows
local notation "jfull" => fullSelectedSource A.w A.rows

/-- Actual own-window extension: active centers use their
original inherited patch. Only absent (inactive in the
native actual saturated chart) are singleton identity. -/
def actualFirstRatioWindows432:NativeWindowRoster G where
  patch x:=if h:∃i:I,A.w.loc i=x then A.w.patch (Classical.choose h) else {x}
  center x:=by
    split
    · rename_i h
      rw [←Classical.choose_spec h]
      exact A.w.center (Classical.choose h)
    · simp

theorem actualFirstRatioWindows_loc432(i:I):
    (actualFirstRatioWindows432 A).patch (A.w.loc i)=A.w.patch i:=by
  unfold actualFirstRatioWindows432
  simp only
  have h:∃k:I,A.w.loc k=A.w.loc i:=⟨i,rfl⟩
  rw [dif_pos h]
  rw [A.w.loc.injective (Classical.choose_spec h)]

def actualFirstRatioUsedLoc432:Used↪G:=
  (⟨Subtype.val,Subtype.val_injective⟩ : Used↪I).trans A.w.loc

def actualFirstRatioStableKey432:RatioLabel G Used→RatioLabel G G
  | .linear i=>.linear (actualFirstRatioUsedLoc432 A i)
  | .quadratic i j x l=>.quadratic (actualFirstRatioUsedLoc432 A i)
      (actualFirstRatioUsedLoc432 A j) x l

theorem actualFirstRatioStableKey_inj432:
    Function.Injective (actualFirstRatioStableKey432 A):=by
  intro p q h
  cases p <;> cases q <;>
    simp_all [actualFirstRatioStableKey432,
      (actualFirstRatioUsedLoc432 A).injective.eq_iff]

theorem actualFirstRatioStableReads432(q:RatioLabel G Used):
    ratioFullReads (actualFirstRatioUsedLoc432 A) q=
      ratioFullReads (Function.Embedding.refl G) (actualFirstRatioStableKey432 A q):=by
  cases q <;> rfl

variable (β:ℂ)
local notation "g" => (Real.sqrt A.y)⁻¹
def actualFirstRatioValue432(q:RatioLabel G Used)(z:Used→ℝ):ℂ:=
  Complex.exp (ratioExponent Qfull (actualFirstRatioWindows432 A) jfull β g
    (actualFirstRatioUsedLoc432 A) z q)-1

def actualFirstRatioPrice432(q:RatioLabel G Used):ℝ:=
  ratioPrice Qfull (actualFirstRatioWindows432 A) jfull β g (actualFirstRatioUsedLoc432 A) q

theorem actualFirstRatioStableCoefficient432(q:RatioLabel G Used):
    ratioCoefficient Qfull (actualFirstRatioWindows432 A) jfull β g
      (actualFirstRatioUsedLoc432 A) q=
    ratioCoefficient Qfull (actualFirstRatioWindows432 A) jfull β g
      (Function.Embedding.refl G) (actualFirstRatioStableKey432 A q):=by
  cases q <;> rfl

/-- Physical stable identity retains actual Used endpoint values,
including repeated equal endpoint. No independently sampled z. -/
theorem actualFirstRatioEndpointStable432(q:RatioLabel G Used):
    (ratioEndpoints q).map (actualFirstRatioUsedLoc432 A)=
      ratioEndpoints (actualFirstRatioStableKey432 A q):=by
  cases q <;> rfl

end Step17Source.Occupied.Marked
