import XuGap.ActualU2OriginalDenominator
import XuGap.ActualU1SourceWellDefinedU01
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
set_option linter.unusedSectionVars false
namespace XuGap.ActualU2SectorProjection
noncomputable section
open scoped Matrix BigOperators Matrix.L2OpNorm Kronecker
open ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2JDet ActualU1AdmittedPolarityU01 ActualU1PolaritySpectralU01
variable {n:ℕ} [NeZero n]

def chirPlus : Op n := (1/2:ℂ) • (1+chir)
def chirMinus : Op n := (1/2:ℂ) • (1-chir)
def occupied (U:Config n) : Op n := (1/2:ℂ) • (1+polarity (wilsonH U))

theorem chirPlus_projector : chirPlus (n:=n)*chirPlus=chirPlus := by
  unfold chirPlus
  simp only [smul_mul_assoc,mul_smul_comm,smul_smul,mul_add,add_mul,mul_one,one_mul,actual_chir_sq]
  module

theorem chirPlus_selfadjoint : star (chirPlus (n:=n))=chirPlus := by
  unfold chirPlus
  rw [star_smul,star_add,star_one,actual_chir_star,show star (1/2:ℂ)=1/2 by norm_num]

theorem occupied_projector (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0) : occupied U*occupied U=occupied U := by
  unfold occupied
  simp only [smul_mul_assoc,mul_smul_comm,smul_smul,mul_add,add_mul,mul_one,one_mul,actual_polarity_square β U h]
  module

theorem occupied_selfadjoint (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0) : star (occupied U)=occupied U := by
  unfold occupied
  rw [star_smul,star_add,star_one,actual_polarity_star β U h,show star (1/2:ℂ)=1/2 by norm_num]

theorem literal_occupied_overlap (U:Config n) : overlap U=chirPlus*occupied U+chirMinus*(1-occupied U) := by
  unfold overlap chirPlus chirMinus occupied
  simp only [smul_mul_assoc,mul_smul_comm,smul_smul,mul_add,add_mul,sub_mul,mul_sub,mul_one,one_mul]
  module

theorem actual_chir_trace_zero : Matrix.trace (chir (n:=n))=0 := by
  unfold chir
  rw [liftSpin_kronecker,Matrix.trace_kronecker,Matrix.trace_kronecker]
  have h : Matrix.trace gradingSpin=0 := by
    unfold Matrix.trace
    rw [Fin.sum_univ_four]
    change (1:ℂ)+1+(-1)+(-1)=0
    norm_num
  rw [h,zero_mul,mul_zero]

def positiveRank (U:Config n) : ℕ := ∑ i : Slot n, if 0<(actual_wilson_hermitian U).eigenvalues i then 1 else 0

def nativeSector (U:Config n) : ℤ := (6*n^4:ℕ)-(positiveRank U:ℤ)

theorem slotCard : Fintype.card (Slot n)=12*n^4 := by
  rw [Fintype.card_congr (slotOrder n),Fintype.card_fin,slotCount_eq]

theorem polarity_trace_rank (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0) :
    Matrix.trace (polarity (wilsonH U)) = (2:ℂ)*(positiveRank U:ℂ)-(12*n^4:ℕ) := by
  rw [actual_polarity_is_spectral_sign β U h]
  unfold spec
  let W := (actual_wilson_hermitian U).eigenvectorUnitary
  have hW:star W.val*W.val=1 := W.property.1
  change Matrix.trace ((W.val * Matrix.diagonal _) * star W.val)=_
  rw [Matrix.trace_mul_comm,←mul_assoc,hW,one_mul,Matrix.trace_diagonal]
  unfold positiveRank
  push_cast
  have hsum : (∑ i:Slot n, ((if 0<(actual_wilson_hermitian U).eigenvalues i then 1 else -1:ℝ):ℂ)) =
      ∑ i:Slot n, ((2:ℂ)*(if 0<(actual_wilson_hermitian U).eigenvalues i then 1 else 0:ℕ)-1) := by
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> norm_num
  rw [hsum,Finset.sum_sub_distrib,←Finset.mul_sum]
  simp [slotCard]
  ring

theorem occupied_trace_rank (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0) : Matrix.trace (occupied U)=(positiveRank U:ℂ) := by
  unfold occupied
  rw [Matrix.trace_smul,Matrix.trace_add,Matrix.trace_one,polarity_trace_rank β U h,slotCard]
  push_cast
  simp only [smul_eq_mul]
  ring

theorem actual_axial_index_integer (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0) :
    Matrix.trace (chir*(1-overlap U))=(nativeSector U:ℂ) := by
  have hE : chir*(1-overlap U)=(1/2:ℂ) • (chir-polarity (wilsonH U)) := by
    unfold overlap
    simp only [mul_sub,mul_one,mul_smul_comm,mul_add,actual_chir_sq,one_mul,smul_add,smul_sub]
    rw [←mul_assoc chir chir,actual_chir_sq,one_mul]
    module
  rw [hE,Matrix.trace_smul,Matrix.trace_sub,actual_chir_trace_zero,polarity_trace_rank β U h]
  unfold nativeSector
  push_cast
  simp only [smul_eq_mul]
  ring

#print axioms chirPlus_projector
#print axioms chirPlus_selfadjoint
#print axioms occupied_projector
#print axioms occupied_selfadjoint
#print axioms literal_occupied_overlap
#print axioms actual_chir_trace_zero
#print axioms slotCard
#print axioms polarity_trace_rank
#print axioms occupied_trace_rank
#print axioms actual_axial_index_integer
end
end XuGap.ActualU2SectorProjection
