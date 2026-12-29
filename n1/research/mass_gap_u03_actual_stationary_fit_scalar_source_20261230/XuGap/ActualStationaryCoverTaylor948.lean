import XuGap.ActualStationaryCoverPowers948
import XuGap.ActualStationaryCoverSeries948
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Basic

/-! The genuine binomial/logarithmic/etc. coefficient sequence
can be summed on one common cover under a geometric defect
bound. This theorem applies to the original sign coefficients
(|c_j|≤1) without imposing an artificial finite-matrix norm. -/
noncomputable section
namespace XuGap.ActualStationaryCoverTaylor948
open XuGap.ActualStationaryCoverProduct948
open XuGap.ActualStationaryCoverPowers948
open XuGap.ActualStationaryCoverSeries948
variable {I L A:Type*} [AddCommGroup L] [DecidableEq L]
  [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A]

def seriesTerm (shift:I→L→I) (E:I→L→A) (c:ℕ→ℂ)
    (j:ℕ) (x:I) (d:L):A:=c (j+1) • powCover shift E (j+1) x d

def coverTaylor (shift:I→L→I) (E:I→L→A) (c:ℕ→ℂ)
    (x:I) (d:L):A:=∑'j:ℕ,seriesTerm shift E c j x d

set_option maxHeartbeats 1000000 in
theorem term_bound (w:L→ℝ) (hw:∀r,1≤w r) (h0:w 0=1)
    (ht:∀r s,w (r+s)≤w r*w s) (shift:I→L→I)
    (E:I→L→A) (c:ℕ→ℂ) (hc:∀j,‖c j‖≤1) (ρ:ℝ) (hρ:0≤ρ)
    (hE:CoverBound w E ρ) (j:ℕ):
    CoverBound w (seriesTerm shift E c j) (ρ^(j+1)):=by
  intro x
  have hP:=powCover_bound w hw h0 ht shift E ρ hρ hE (j+1) x
  have hpoint(r:L):w r*‖seriesTerm shift E c j x r‖≤w r*‖powCover shift E (j+1) x r‖:=by
    unfold seriesTerm
    rw [norm_smul]
    apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (hw r))
    exact (mul_le_mul_of_nonneg_right (hc _) (norm_nonneg _)).trans_eq (one_mul _)
  have hs:=Summable.of_nonneg_of_le (fun r=>mul_nonneg (zero_le_one.trans (hw r)) (norm_nonneg _)) hpoint hP.1
  exact ⟨hs,(hs.tsum_le_tsum hpoint hP.1).trans hP.2⟩

theorem cover_taylor_bound (w:L→ℝ) (hw:∀r,1≤w r) (h0:w 0=1)
    (ht:∀r s,w (r+s)≤w r*w s) (shift:I→L→I)
    (E:I→L→A) (c:ℕ→ℂ) (hc:∀j,‖c j‖≤1) (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ<1)
    (hE:CoverBound w E ρ):
    CoverBound w (coverTaylor shift E c) (ρ/(1-ρ)):=by
  intro x
  have hg:Summable (fun j:ℕ=>ρ^j):=summable_geometric_of_lt_one hρ hρ1
  have hgt:Summable (fun j:ℕ=>ρ^(j+1)):=(summable_nat_add_iff 1).mpr hg
  obtain ⟨_,hS,hB⟩:=weighted_series w hw (fun j r=>seriesTerm shift E c j x r)
    (fun j=>ρ^(j+1)) hgt (fun j=>term_bound w hw h0 ht shift E c hc ρ hρ hE j x)
  have he:(∑'j:ℕ,ρ^(j+1))=ρ/(1-ρ):=by
    simp_rw [pow_succ]
    rw [tsum_mul_right,tsum_geometric_of_lt_one hρ hρ1,div_eq_mul_inv,mul_comm]
  exact ⟨hS,hB.trans_eq he⟩
end XuGap.ActualStationaryCoverTaylor948
end
#print axioms XuGap.ActualStationaryCoverTaylor948.term_bound
#print axioms XuGap.ActualStationaryCoverTaylor948.cover_taylor_bound
