import XuGap.NativeStationaryInheritanceSum947

/-! Actual inherited Taylor coefficient Eq.(2) with its COUNTABLE
path/mark roster, not a fitted finite coefficient table. Fine/coarse
endpoint sets and ordered curvature slots are finite; all original
countable labels retain their individual mark assignment. -/
noncomputable section
namespace XuGap.ActualStationaryInheritedCountable948
open scoped BigOperators
open XuGap.NativeStationaryInheritanceSum947
variable {Y U V Z P Q Λ:Type*} [Fintype U] [Fintype V] [Fintype Z] [Fintype Q]

theorem countable_inherited_row (k:ℕ) (Ep:Y→U→ℝ) (Eh:V→Z→ℝ) (Ψ:P→Q→ℝ)
    (H:U→V→Λ→ℝ) (marks:U→V→Λ→Fin k→P)
    (y:Y) (Cp Ch Cψ W:ℝ)
    (_hCp:0≤Cp) (hCh:0≤Ch) (hCψ:0≤Cψ) (hW:0≤W)
    (hEp0:∀ y u,0≤Ep y u) (hEh0:∀ v z,0≤Eh v z)
    (hψ0:∀ p q,0≤Ψ p q) (hH0:∀ u v l,0≤H u v l)
    (hS:∀ u v,Summable (H u v))
    (hEp:∑ u,Ep y u≤Cp) (hEh:∀ v,∑ z,Eh v z≤Ch)
    (hψ:∀ p,∑ q,Ψ p q≤Cψ) (hRow:∀ u,∑ v,∑' l,H u v l≤W):
    (∑ u,Ep y u*(∑ v,∑' l,H u v l*(∑ z,Eh v z*
      (∑ q:Fin k→Q,∏ i:Fin k,Ψ (marks u v l i) (q i)))))≤Cp*Ch*Cψ^k*W := by
  let S:=fun u v l=>∑ z,Eh v z*(∑ q:Fin k→Q,∏ i:Fin k,Ψ (marks u v l i) (q i))
  have hS0 (u:U) (v:V) (l:Λ):0≤S u v l:=by
    unfold S
    exact Finset.sum_nonneg (fun z _=>mul_nonneg (hEh0 v z)
      (Finset.sum_nonneg (fun q _=>Finset.prod_nonneg (fun i _=>hψ0 _ _))))
  have hSbound (u:U) (v:V) (l:Λ):S u v l≤Ch*Cψ^k:=by
    unfold S
    rw [←Finset.sum_mul]
    exact mul_le_mul (hEh v) (curl_slot_sum k Ψ (marks u v l) Cψ hCψ hψ0 hψ)
      (Finset.sum_nonneg (fun q _=>Finset.prod_nonneg (fun i _=>hψ0 _ _))) hCh
  have hinner (u:U) (v:V) :
      (∑' l,H u v l*S u v l)≤(∑' l,H u v l)*(Ch*Cψ^k) := by
    have hh:Summable (fun l=>H u v l*(Ch*Cψ^k)):=(hS u v).mul_right _
    have hle:∀ l,H u v l*S u v l≤H u v l*(Ch*Cψ^k):=
      fun l=>mul_le_mul_of_nonneg_left (hSbound u v l) (hH0 u v l)
    have hsum:Summable (fun l=>H u v l*S u v l):=
      Summable.of_nonneg_of_le (fun l=>mul_nonneg (hH0 u v l) (hS0 u v l)) hle hh
    exact (hsum.tsum_le_tsum hle hh).trans_eq (tsum_mul_right)
  have houter (u:U) :
      (∑ v,∑' l,H u v l*S u v l)≤W*(Ch*Cψ^k) := calc
    _ ≤ ∑ v,(∑' l,H u v l)*(Ch*Cψ^k):=Finset.sum_le_sum (fun v _=>hinner u v)
    _ = (∑ v,∑' l,H u v l)*(Ch*Cψ^k):=by rw [Finset.sum_mul]
    _ ≤ _:=mul_le_mul_of_nonneg_right (hRow u) (by positivity)
  change (∑ u,Ep y u*(∑ v,∑' l,H u v l*S u v l))≤_
  calc
    _≤∑ u,Ep y u*(W*(Ch*Cψ^k)):=Finset.sum_le_sum (fun u _=>mul_le_mul_of_nonneg_left (houter u) (hEp0 y u))
    _=(∑ u,Ep y u)*(W*(Ch*Cψ^k)):=by rw [Finset.sum_mul]
    _≤_:= (mul_le_mul_of_nonneg_right hEp (by positivity)).trans_eq (by ring)

end XuGap.ActualStationaryInheritedCountable948
end

#print axioms XuGap.ActualStationaryInheritedCountable948.countable_inherited_row
