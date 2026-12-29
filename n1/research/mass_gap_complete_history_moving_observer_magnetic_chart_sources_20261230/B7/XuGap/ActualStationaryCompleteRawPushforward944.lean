import XuGap.ActualStationaryCompleteRawRead944
import Mathlib.MeasureTheory.Integral.Prod

/-! Exact joint original fine/coarse Haar law and full tag roster.
The forward normalized predictor law V|U is NOT the normalized
backward law of a given V. The actual blocked coefficient is the
unnormalized integral over the fine field with its signed weight.
Same complete R=(site,bond,tree), same Q, one physical weighted
coefficient F. Fubini proves literal duality for any admissible
finite source, including a retained detector on V. -/
noncomputable section
namespace XuGap.ActualStationaryCompleteRawPushforward944
open MeasureTheory
open scoped BigOperators
open XuGap
open XuGap.ActualFiniteSU2OverlapU01 (SU2 Site Link Config linkMeasure)

variable {n m:ℕ} {A B T:Type}[Fintype A][Fintype B][Fintype T]

abbrev Tag := OriginalWholeTag944 m A B T

def jointCoeff (y:ℝ)
    (s:Config n→Site m→A→ℝ)
    (b:Config n→(Site m→A)→Link m→B→ℝ)
    (t:Config n→(Site m→A)→(Link m→B)→T→ℝ)
    (Q:Config n→Tag (m:=m) (A:=A) (B:=B) (T:=T)→Config m)
    (F:Config n→Tag (m:=m) (A:=A) (B:=B) (T:=T)→Config m→ℂ)
    (U:Config n)(V:Config m):ℂ:=
  ∑ R:OriginalWholeTag944 m A B T,F U R V*
    (originalRawRosterDensity944 y (Q U R) V:ℂ)*
    (originalWholeWeight944 s b t U R:ℂ)

theorem actual_held_forward_identity (y:ℝ)
    (s:Config n→Site m→A→ℝ)
    (b:Config n→(Site m→A)→Link m→B→ℝ)
    (t:Config n→(Site m→A)→(Link m→B)→T→ℝ)
    (Q:Config n→OriginalWholeTag944 m A B T→Config m)
    (F:Config n→OriginalWholeTag944 m A B T→Config m→ℂ)
    (φ:Config m→ℂ)
    (hV:∀ U R,Integrable (fun V=>φ V*F U R V*
      (originalRawRosterDensity944 y (Q U R) V:ℂ)) (linkMeasure m))
    (hJoint:Integrable (fun p:Config n×Config m=>
      jointCoeff y s b t Q (fun U R V=>φ V*F U R V) p.1 p.2)
      ((linkMeasure n).prod (linkMeasure m))):
    (∫ V:Config m,φ V*(∫ U:Config n,jointCoeff y s b t Q F U V
      ∂linkMeasure n) ∂linkMeasure m)=
    ∫ U:Config n, ∑ R:OriginalWholeTag944 m A B T,
      (∫ V:Config m,φ V*F U R V*
        (originalRawRosterDensity944 y (Q U R) V:ℂ) ∂linkMeasure m)*
      (originalWholeWeight944 s b t U R:ℂ) ∂linkMeasure n:=by
  letI : IsProbabilityMeasure (linkMeasure n):=by
    unfold linkMeasure
    infer_instance
  letI : IsProbabilityMeasure (linkMeasure m):=by
    unfold linkMeasure
    infer_instance
  let J (U:Config n) (V:Config m):ℂ:=
    jointCoeff y s b t Q (fun U R V=>φ V*F U R V) U V
  have hId:∀ U V,J U V=φ V*jointCoeff y s b t Q F U V:=by
    intro U V
    unfold J jointCoeff
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro R _
    ring
  calc
    _=(∫ V:Config m,∫ U:Config n,J U V ∂linkMeasure n ∂linkMeasure m):=by
      apply integral_congr_ae
      filter_upwards [] with V
      simp_rw [hId,integral_const_mul]
    _=(∫ U:Config n,∫ V:Config m,J U V ∂linkMeasure m ∂linkMeasure n):=
      (integral_integral_swap (f:=J) hJoint).symm
    _=_:=by
      apply integral_congr_ae
      filter_upwards [] with U
      unfold J jointCoeff
      rw [integral_finset_sum Finset.univ (fun R _=>
        (hV U R).mul_const (originalWholeWeight944 s b t U R:ℂ))]
      simp_rw [integral_mul_const]

end XuGap.ActualStationaryCompleteRawPushforward944
end
#print axioms XuGap.ActualStationaryCompleteRawPushforward944.actual_held_forward_identity
