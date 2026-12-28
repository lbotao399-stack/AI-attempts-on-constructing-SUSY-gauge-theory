import XuGap.ActualRapidBandMapOfRows
import XuGap.ActualRapidSeminorm
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 (R:UnitResolution H) (D:ℕ→ℕ→H→L[ℂ] H)
 (hL:∀ j k,R.band j*D j k=D j k)
 (hRows:∀ p:ℕ,∃ C:ℝ,∃ m:ℕ,0≤C∧∀ j k:ℕ,(1+(j:ℝ))^p*‖D j k‖≤C*(1+(k:ℝ))^m)
include hRows in
theorem actualBlockColumn_summable (k:ℕ):Summable (fun j=>D j k):=by
  obtain ⟨C,m,hC,h⟩:=hRows 2
  have hs:Summable (fun j:ℕ=>C*(1+(k:ℝ))^m*(1/(1+(j:ℝ))^2)):=by
    have hh:Summable (fun j:ℕ=>1/((j:ℝ)+1)^2):=by
      simpa [Nat.cast_add] using (summable_nat_add_iff 1).mpr
        (Real.summable_one_div_nat_pow.mpr (by decide:1<(2:ℕ)))
    exact (hh.mul_left _).congr (fun j=>by rw [add_comm (j:ℝ)])
  apply Summable.of_norm_bounded _ hs
  intro j
  rw [mul_one_div,le_div_iff₀ (by positivity)]
  simpa [mul_comm] using h j k
def actualBlockColumn (k:ℕ):H→L[ℂ] H:=∑' j,D j k
omit [CompleteSpace H] in
include hL in
theorem actualBlock_left_select (j k l:ℕ):
    R.band j*D l k=if j=l then D l k else 0:=by
  have hd:R.band j*R.band l=if j=l then R.band l else 0:=by
    ext v
    rw [ContinuousLinearMap.mul_apply,R.diagonal]
    split <;> rfl
  calc
    _ = R.band j*(R.band l*D l k):=by rw [hL]
    _ = (R.band j*R.band l)*D l k:=by rw [mul_assoc]
    _ = _:=by rw [hd];split <;> simp [hL]
include hL hRows in
theorem actualBlockColumn_slice (j k:ℕ) (v:H):
    R.band j (actualBlockColumn D k v)=D j k v:=by
  unfold actualBlockColumn
  have h:=actualBlockColumn_summable D hRows k
  have he:(∑' l,D l k) v=∑' l,D l k v:=(ContinuousLinearMap.apply ℂ H v).map_tsum h
  have hs:Summable (fun l=>D l k v):=(ContinuousLinearMap.apply ℂ H v).summable h
  rw [he,(R.band j).map_tsum hs]
  change (∑' l,(R.band j*D l k) v)=_
  simp_rw [actualBlock_left_select R D hL j k]
  rw [tsum_eq_single j]
  · simp
  · intro l hl
    simp [Ne.symm hl]
include hL hRows in
def actualRapidBandMapOfBlocks:ActualRapidBandMap R:=
  actualRapidBandMapOfRows R (actualBlockColumn D) (by
    intro p
    obtain ⟨C,m,hC,h⟩:=hRows p
    refine ⟨C,m,hC,fun j k v=>?_⟩
    rw [actualBlockColumn_slice R D hL hRows]
    exact (mul_le_mul_of_nonneg_left ((D j k).le_opNorm v) (by positivity)).trans
      (by rw [←mul_assoc];exact mul_le_mul_of_nonneg_right (h j k) (norm_nonneg _)))
#print axioms XuGap.actualBlockColumn_summable
#print axioms XuGap.actualBlock_left_select
#print axioms XuGap.actualBlockColumn_slice
#print axioms XuGap.actualRapidBandMapOfBlocks
end XuGap
