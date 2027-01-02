import ActualIntrinsicNativeSaturatedCoordinateReplayJan02
import ActualIntrinsicMaskedWindowReplayJan02

/-! Actual global trace nested Used and canonical saturated Used
are output-principal windows on the original same physical
coordinate sources. This bridge consumes the actual trace subset
and its original nested equivalence, never a fresh covariance.
Source-only. -/
namespace Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 Matrix MeasureTheory
noncomputable section
variable {I J G R:Type*}[Fintype I][Fintype J][DecidableEq I][DecidableEq J]
  [DecidableEq G][Fintype R]
variable (w:Windows I G)(v:Windows J G)
variable (U:Finset I)(Utrace:Finset I)(Vtrace:Finset J)
variable (hsub:Utrace⊆U)
local notation "T"=>((Finset.univ:Finset U).filter fun i=>i.val∈Utrace)
local notation "WG"=>actualUsedCoordinateWindow (actualUsedCoordinateWindow w U) T
local notation "W0"=>actualUsedCoordinateWindow w Utrace
local notation "VL"=>actualUsedCoordinateWindow v Vtrace

/-- Exactly the original global master TraceNestedEquiv,
with its literal val.val physical coordinate. -/
def actualIntrinsicGlobalNestedEquivJan02:T≃Utrace where
  toFun i:=⟨i.val.val,(Finset.mem_filter.mp i.property).2⟩
  invFun i:=⟨⟨i.val,hsub i.property⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,i.property⟩⟩
  left_inv i:=by apply Subtype.ext;apply Subtype.ext;rfl
  right_inv i:=by apply Subtype.ext;rfl

theorem actualIntrinsicGlobalNestedRangeJan02:
    Set.range WG.loc=Set.range W0.loc:=by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨actualIntrinsicGlobalNestedEquivJan02 U Utrace hsub i,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨(actualIntrinsicGlobalNestedEquivJan02 U Utrace hsub).symm i,rfl⟩

/-- Reindex the LITERAL original nested trace and the local
actual saturated trace via their shared physical image.
Each actual patch remains the full original patch. -/
variable (himage:Set.range W0.loc=Set.range VL.loc)
local notation "hAll"=> (actualIntrinsicGlobalNestedRangeJan02 w U Utrace hsub).trans himage
local notation "e"=>actualCrossTraceCoordinateEquivJan02 WG VL hAll

theorem actualIntrinsicGlobalNestedLocationJan02(i:T):
    VL.loc (e i)=w.loc i.val.val:=
  actualCrossTraceCoordinateAtJan02 WG VL hAll i

theorem actualIntrinsicGlobalNestedPatchJan02
    (hp:∀i:Utrace,W0.patch i=VL.patch
      (actualCrossTraceCoordinateEquivJan02 W0 VL himage i))(i:T):
    WG.patch i=VL.patch (e i):=by
  let j:=actualIntrinsicGlobalNestedEquivJan02 U Utrace hsub i
  have he:e i=actualCrossTraceCoordinateEquivJan02 W0 VL himage j:=by
    apply VL.loc.injective
    rw [actualCrossTraceCoordinateAtJan02,actualCrossTraceCoordinateAtJan02]
    rfl
  rw [he]
  exact hp j

/-- Original signed normalized Gaussian coefficient. The explicit
Utrace subset is the global trace (after class marginal), Vtrace
is the canonical full color-saturated chart. Hypotheses are
physical active patch/row and pointwise weighted coefficient
equality, not equality of integrated weights or normalized
denominators. -/
theorem actualIntrinsicGlobalNestedIntegralJan02
    (A A':Rows G R)
    (hp:∀i:Utrace,W0.patch i=VL.patch
      (actualCrossTraceCoordinateEquivJan02 W0 VL himage i))
    (hm:∀i:T,∀x∈WG.patch i,x∈WG.active↔x∈VL.active)
    (hL:∀i:T,∀x∈WG.patch i,x∈WG.active→∀r,A.L r x=A'.L r x)
    (hC:(WG.cov A).PosDef)(hD:(VL.cov A').PosDef)
    (y:ℝ)(hy:0<y)(β:ℂ)(hβ:0<β.re)
    (f:(T→ℝ)→ℂ)(f':(Vtrace→ℝ)→ℂ)
    (hf:∀z,f z=f' (z∘e.symm)):
    (∫z:T→ℝ,f z*actualComplexDensity
      (actualHeldLocalPrecision (actualUsedCoordinateWindow w U) A T y) β z)=
      ∫z:Vtrace→ℝ,f' z*actualComplexDensity (actualHeldLocalPrecision v A' Vtrace y) β z:=by
  exact actualIntrinsicCrossMaskedWindowIntegralJan02 WG VL A A' hAll
    (actualIntrinsicGlobalNestedPatchJan02 w v U Utrace Vtrace hsub himage hp)
    hm hL hC hD y hy β hβ f f' hf
end
end Step17Source.Occupied.HardTwo
