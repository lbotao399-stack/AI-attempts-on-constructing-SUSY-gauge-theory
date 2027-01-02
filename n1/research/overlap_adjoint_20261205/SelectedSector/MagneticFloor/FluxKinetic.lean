import SelectedSector.FluxCycles

/-! Specialize the Clifford calculation of ActualU2FlatKinetic to
the flat magnetic frame. Its two seam matrices commute in colour. -/
noncomputable section
open Set Filter Topology MeasureTheory LatticeGap
open scoped Matrix Matrix.L2OpNorm BigOperators
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open ActualFiniteSU2OverlapU01 ActualU1WilsonFrameU01 ActualU1WilsonGapAlgebraU01
open ActualU1BlockShiftU01 ActualU1AdjointAlgebraU01 ActualU2GaugeMass ActualU2APShiftPower
open LatticeDag.Periodic
variable {n : ℕ} [NeZero n]

def fluxFrame (n:ℕ) [NeZero n] := LatticeDag.Periodic.frame (identityConfig n)

theorem flux_diff_commute (μ ν:Fin 4) : Commute ((fluxFrame n).diff μ) ((fluxFrame n).diff ν) := by
  let W:=fluxFrame n
  have h : Switch (W.T μ) (W.T ν) 0 := Switch.fromCommute (flux_commute μ ν)
  have hh := W.diff_switch (W.diff_switch h).symm
  change ‖W.diff ν*W.diff μ-W.diff μ*W.diff ν‖≤0 at hh
  have hz : W.diff ν*W.diff μ-W.diff μ*W.diff ν=0 := norm_eq_zero.mp (le_antisymm hh (norm_nonneg _))
  exact (sub_eq_zero.mp hz).symm

theorem flux_lap_diff_commute (μ ν:Fin 4) : Commute ((fluxFrame n).lap μ) ((fluxFrame n).diff ν) := by
  let W:=fluxFrame n
  have h : Switch (W.T ν) (W.T μ) 0 := Switch.fromCommute (flux_commute ν μ)
  have hh := W.lap_switch (W.diff_switch h).symm
  change ‖W.lap μ*W.diff ν-W.diff ν*W.lap μ‖≤0 at hh
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hh (norm_nonneg _)))

def fluxKinetic (n:ℕ) [NeZero n] : Op n := ∑ μ:Fin 4,(fluxFrame n).gamma μ*(fluxFrame n).diff μ
def fluxEven (n:ℕ) [NeZero n] : Op n := -1+∑ μ:Fin 4,(fluxFrame n).lap μ

theorem fluxKinetic_star : star (fluxKinetic n)= -fluxKinetic n := by
  unfold fluxKinetic
  rw [star_sum,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let W:=fluxFrame n
  change star (W.gamma i*W.diff i)=-(W.gamma i*W.diff i)
  rw [star_mul,W.gammaSA,W.diff_skew,neg_mul,←(W.spin_diff i i).eq]

theorem fluxEven_star : star (fluxEven n)=fluxEven n := by
  unfold fluxEven
  simp only [star_add,star_neg,star_one,star_sum,WilsonFrame.lap_star]

theorem fluxKinetic_pair_cancel (μ ν:Fin 4) (h:μ≠ν) :
    (fluxFrame n).gamma μ*(fluxFrame n).diff μ*((fluxFrame n).gamma ν*(fluxFrame n).diff ν)+
    (fluxFrame n).gamma ν*(fluxFrame n).diff ν*((fluxFrame n).gamma μ*(fluxFrame n).diff μ)=0 := by
  let W:=fluxFrame n
  change W.gamma μ*W.diff μ*(W.gamma ν*W.diff ν)+W.gamma ν*W.diff ν*(W.gamma μ*W.diff μ)=0
  have hpair (i j:Fin 4) : W.gamma i*W.diff i*(W.gamma j*W.diff j)=(W.gamma i*W.gamma j)*(W.diff i*W.diff j) := by
    rw [mul_assoc,←mul_assoc (W.diff i),←(W.spin_diff j i).eq,mul_assoc,←mul_assoc]
  rw [hpair,hpair,W.cliff μ ν h,(flux_diff_commute μ ν).eq]
  simp [neg_mul,W]

theorem fluxKinetic_self_mul (μ:Fin 4) :
    (fluxFrame n).gamma μ*(fluxFrame n).diff μ*((fluxFrame n).gamma μ*(fluxFrame n).diff μ)=
    (fluxFrame n).diff μ*(fluxFrame n).diff μ := by
  let W:=fluxFrame n
  change W.gamma μ*W.diff μ*(W.gamma μ*W.diff μ)=W.diff μ*W.diff μ
  rw [mul_assoc,←mul_assoc (W.diff μ),←(W.spin_diff μ μ).eq,mul_assoc,←mul_assoc,W.gammaSq,one_mul]

theorem fluxKinetic_square : fluxKinetic n * fluxKinetic n = ∑ i:Fin 4,(fluxFrame n).diff i*(fluxFrame n).diff i := by
  let W:=fluxFrame n
  let B (i:Fin 4):Op n := W.gamma i*W.diff i
  change (∑ i,B i)*(∑ i,B i)=_
  have h : (∑ i,B i)*(∑ i,B i)=
      (B 0*B 0+B 1*B 1+B 2*B 2+B 3*B 3)+
      (B 0*B 1+B 1*B 0)+(B 0*B 2+B 2*B 0)+(B 0*B 3+B 3*B 0)+
      (B 1*B 2+B 2*B 1)+(B 1*B 3+B 3*B 1)+(B 2*B 3+B 3*B 2) := by
    simp only [Fin.sum_univ_four]
    noncomm_ring
  rw [h]
  have hcancel (i j:Fin 4) (hij:i≠j) : B i*B j+B j*B i=0 := fluxKinetic_pair_cancel i j hij
  have hs (i:Fin 4) : B i*B i=W.diff i*W.diff i := fluxKinetic_self_mul i
  rw [hcancel 0 1 (by decide),hcancel 0 2 (by decide),hcancel 0 3 (by decide),
    hcancel 1 2 (by decide),hcancel 1 3 (by decide),hcancel 2 3 (by decide)]
  simp [hs,Fin.sum_univ_four,W]

theorem fluxKinetic_gram : star (fluxKinetic n)*fluxKinetic n =
    ∑ i:Fin 4, star ((fluxFrame n).diff i)*(fluxFrame n).diff i := by
  rw [fluxKinetic_star,neg_mul,fluxKinetic_square,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [(fluxFrame n).diff_skew,neg_mul]

#print axioms XuGap.SelectedSector.fluxFrame
#print axioms XuGap.SelectedSector.flux_diff_commute
#print axioms XuGap.SelectedSector.flux_lap_diff_commute
#print axioms XuGap.SelectedSector.fluxKinetic
#print axioms XuGap.SelectedSector.fluxEven
#print axioms XuGap.SelectedSector.fluxKinetic_star
#print axioms XuGap.SelectedSector.fluxEven_star
#print axioms XuGap.SelectedSector.fluxKinetic_pair_cancel
#print axioms XuGap.SelectedSector.fluxKinetic_self_mul
#print axioms XuGap.SelectedSector.fluxKinetic_square
#print axioms XuGap.SelectedSector.fluxKinetic_gram
end XuGap.SelectedSector
