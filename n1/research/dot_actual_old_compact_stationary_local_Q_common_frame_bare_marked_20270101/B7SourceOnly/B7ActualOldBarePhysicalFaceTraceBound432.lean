import B7ActualOldBareEntirePhysicalDenominator432
import B7ActualOldNativeDoubledParityReplicaWilson432
import XuGap.ActualU1GaugeAdmissionU01

/-! Literal single-period original A face trace bound, six unoriented
faces per site. Applies to P cover plaquettes at embed x as well.
Finite raw-volume bound only, not physical retained-volume. -/
noncomputable section
namespace B7ActualOldBarePartition
open XuGap.ActualFiniteSU2OverlapU01 B7ActualOldNativeDoubledNode
open scoped BigOperators Matrix
variable {n:ℕ}[NeZero n]

theorem fundamental_trace_abs (u:SU2):|traceReal (fundamental u)|≤2:=by
  have h0:=XuGap.ActualSU2HaarU01.unitary_entry_norm u.val 0 0
  have h1:=XuGap.ActualSU2HaarU01.unitary_entry_norm u.val 1 1
  change ‖fundamental u 0 0‖≤1 at h0
  change ‖fundamental u 1 1‖≤1 at h1
  simp only [traceReal,Matrix.trace,Fin.sum_univ_two,Complex.add_re]
  exact (abs_add_le _ _).trans
    (add_le_add ((Complex.abs_re_le_norm _).trans h0) ((Complex.abs_re_le_norm _).trans h1))

theorem plaquette_trace_half (U:Config n)(x:Site n)(a b:Fin 4):
    |traceReal (plaquette U x a b)/2|≤1:=by
  rw [←groupFace_fundamental,abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  linarith [fundamental_trace_abs (groupFace U x a b)]

theorem actual_face_roster_abs (f:Site n→Fin 4→Fin 4→ℝ)
    (hf:∀x μ ν,|f x μ ν|≤1):
    |∑x:Site n,∑μ:Fin 4,∑ν:Fin 4,if μ<ν then f x μ ν else 0|≤(6:ℝ)*n^4:=by
  calc
    _≤∑x:Site n, |∑μ:Fin 4,∑ν:Fin 4,if μ<ν then f x μ ν else 0| := Finset.abs_sum_le_sum_abs _ _
    _≤∑x:Site n,∑μ:Fin 4,∑ν:Fin 4,if μ<ν then (1:ℝ) else 0:=by
      apply Finset.sum_le_sum
      intro x hx
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      apply Finset.sum_le_sum
      intro μ hμ
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      apply Finset.sum_le_sum
      intro ν hν
      by_cases h:μ<ν
      · simpa [h] using hf x μ ν
      · simp [h]
    _=_:=by
      have hc:(∑μ:Fin 4,∑ν:Fin 4,if μ<ν then (1:ℝ) else 0)=6:=by norm_num [Fin.sum_univ_succ]
      simp [hc,Site,Fintype.card_prod]
      ring

theorem original_face_trace_count (U:Config n):|faceTrace U|≤(6:ℝ)*n^4:=
  actual_face_roster_abs (fun x a b=>traceReal (plaquette U x a b)/2)
    (plaquette_trace_half U)

end B7ActualOldBarePartition
