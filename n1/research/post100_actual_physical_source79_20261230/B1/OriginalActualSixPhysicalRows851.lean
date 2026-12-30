import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring

set_option maxRecDepth 5000
set_option maxHeartbeats 600000
namespace XuGap.ActualSixPhysicalRows851
open scoped Matrix BigOperators
open Matrix
noncomputable section
variable {F B C K :Type} [Fintype F] [Fintype B] [Fintype C] [Fintype K]
  [DecidableEq C]

/-- Actual physical fine parent has two real Lie-vector components,
noise separate, coarse parent two real components. These are the
literal row types in November (10.7),(10.9). -/
abbrev FC (F:Type) := F×Fin 2×Fin 3
abbrev BC (B:Type) := B×Fin 3
abbrev CC (C:Type) := C×Fin 2×Fin 3
abbrev InputRow (F B:Type) := FC F ⊕ BC B

def sqNorm {I:Type} [Fintype I] (v:I→ℝ):ℝ := ∑ i,(v i)^2

def clipped (c b t r:ℝ):ℝ := if r≤t then c*r^2/2 else b*t*r

def clamp (t r:ℝ):ℝ := if r=0 then 1 else min 1 (t/r)

/-- Literal (10.7) physical clamped vector from actual coarse row,
with genuine retained transported selector m. -/
def coarseCarry (t:ℝ) (r:C→ℝ) (m:C→Bool) (e:CC C→ℝ) : CC C→ℝ :=
  fun q=>if q.2.1=0 then clamp t (r q.1)*e q else if m q.1 then e q else 0

/-- Physical indexed six-row evaluator (10.9). It keeps actual
complete truncated M,N and real signed defect, not an assumed
isometry or invented norm correction. Fine/noise data are the
actual direct and transported physical e,Y; scalar bases use
actual clipping. -/
structure Rows (F B C K:Type) where
  cd : ℝ
  bf : ℝ
  t : ℝ
  κ : ℝ
  cdc : ℝ
  bc : ℝ
  tc : ℝ
  r:F→ℝ
  n:B→ℝ
  rc:C→ℝ
  mask:F→Bool
  maskc:C→Bool
  fine:FC F→ℝ
  noise:BC B→ℝ
  coarse:CC C→ℝ
  M:Matrix (InputRow F B) (CC C) ℝ
  N:Matrix K (CC C) ℝ

variable (D:Rows F B C K)

def carry : CC C→ℝ :=
  coarseCarry D.tc D.rc D.maskc D.coarse

def pull : InputRow F B→ℝ := D.M *ᵥ carry D
def compl : K→ℝ := D.N *ᵥ carry D
def eAll : InputRow F B→ℝ := Sum.elim D.fine D.noise

def fineBase (p:F):ℝ :=
  clipped D.cd D.bf D.t (D.r p) +
    (if D.mask p then (∑ c:Fin 3,(D.fine (p,1,c))^2)/2 else 0)

def noiseBase (b:B):ℝ := D.κ * (D.n b)^2 /2

def coarseBase (q:C):ℝ :=
  clipped D.cdc D.bc D.tc (D.rc q)+
    (if D.maskc q then (∑ c:Fin 3,(D.coarse (q,1,c))^2)/2 else 0)

/-- One actual anchor of the fine row, not a whole arbitrary energy
bound. Both physical vector components retained. -/
def fineEnergy (p:F):ℝ :=
  fineBase D p -
    (∑ i:Fin 2,∑ c:Fin 3,pull D (.inl (p,i,c))*D.fine (p,i,c))+
    (∑ i:Fin 2,∑ c:Fin 3,(pull D (.inl (p,i,c)))^2)/2

def noiseEnergy (b:B):ℝ :=
  noiseBase D b-(∑ c:Fin 3,pull D (.inr (b,c))*D.noise (b,c))+
    (∑ c:Fin 3,(pull D (.inr (b,c)))^2)/2

def coarseEnergy (q:C):ℝ :=
  (∑ i:Fin 2,∑ c:Fin 3,carry D (q,i,c)*D.coarse (q,i,c))-
    (∑ i:Fin 2,∑ c:Fin 3,(carry D (q,i,c))^2)/2-coarseBase D q

def mismatchEnergy (q:C):ℝ :=
  ∑ i:Fin 2,∑ c:Fin 3,carry D (q,i,c)*
    ((D.Mᵀ *ᵥ eAll D) (q,i,c)-D.coarse (q,i,c))

def complementEnergy (k:K):ℝ := (compl D k)^2/2

def defectMatrix : Matrix (CC C) (CC C) ℝ :=
  1-D.Mᵀ*D.M-D.Nᵀ*D.N

def defectEnergy (q:C):ℝ :=
  (∑ i:Fin 2,∑ c:Fin 3,carry D (q,i,c)*
     ((defectMatrix D *ᵥ carry D) (q,i,c)))/2

theorem sqNorm_dot {I:Type} [Fintype I] (v:I→ℝ) : sqNorm v=v ⬝ᵥ v := by
  simp [sqNorm,dotProduct,pow_two]

theorem dot_adjoint {I J:Type} [Fintype I] [Fintype J]
    (A:Matrix I J ℝ) (x:J→ℝ) (y:I→ℝ) :
    (A *ᵥ x) ⬝ᵥ y=x ⬝ᵥ Aᵀ *ᵥ y := by
  rw [dotProduct_mulVec,vecMul_transpose]

theorem dot_gram {I J:Type} [Fintype I] [Fintype J]
    (A:Matrix I J ℝ) (x:J→ℝ) :
    x ⬝ᵥ (Aᵀ*A) *ᵥ x=sqNorm (A *ᵥ x) := by
  rw [←mulVec_mulVec,←dot_adjoint,sqNorm_dot]

/-- Exact physical six-row square completion of (10.9), including
actual mismatch and defect for ANY evaluated truncated nonlinear
transported M,N. No isometry assumed and no missing scalar row.
Each literal fine/noise/coarse/N anchor counted exactly once. -/
theorem sixRows_identity :
    (∑ p,fineEnergy D p)+(∑ b,noiseEnergy D b)+(∑ q,coarseEnergy D q)+
      (∑ q,mismatchEnergy D q)+(∑ k,complementEnergy D k)+(∑ q,defectEnergy D q)
    = (∑ p,fineBase D p)+(∑ b,noiseBase D b)-(∑ q,coarseBase D q) := by
  have hF : (∑ p,fineEnergy D p)+(∑ b,noiseEnergy D b)=
      (∑ p,fineBase D p)+(∑ b,noiseBase D b)-((pull D) ⬝ᵥ eAll D)+sqNorm (pull D)/2 := by
    simp only [fineEnergy,noiseEnergy,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_div,
      dotProduct,sqNorm,Fintype.sum_sum_type,Fintype.sum_prod_type,eAll,Sum.elim_inl,Sum.elim_inr]
    ring
  have hC : (∑ q,coarseEnergy D q)=carry D ⬝ᵥ D.coarse -sqNorm (carry D)/2-(∑ q,coarseBase D q) := by
    simp [coarseEnergy,dotProduct,sqNorm,Fintype.sum_prod_type,Finset.sum_add_distrib,
      Finset.sum_sub_distrib,←Finset.sum_div]
  have hM : (∑ q,mismatchEnergy D q)=carry D ⬝ᵥ D.Mᵀ *ᵥ eAll D-carry D ⬝ᵥ D.coarse := by
    simp [mismatchEnergy,dotProduct,Fintype.sum_prod_type,mul_sub,Finset.sum_sub_distrib]
  have hN : (∑ k,complementEnergy D k)=sqNorm (compl D)/2 := by simp [complementEnergy,sqNorm,←Finset.sum_div]
  have hE : (∑ q,defectEnergy D q)=(sqNorm (carry D)-sqNorm (pull D)-sqNorm (compl D))/2 := by
    have h : (∑ q,defectEnergy D q)=(carry D ⬝ᵥ defectMatrix D *ᵥ carry D)/2 := by
      simp [defectEnergy,dotProduct,Fintype.sum_prod_type,←Finset.sum_div]
    rw [h]
    rw [defectMatrix,sub_mulVec,sub_mulVec,one_mulVec,dotProduct_sub,dotProduct_sub,
      dot_gram,dot_gram,←sqNorm_dot]
    rfl
  rw [show (∑ p,fineEnergy D p)+(∑ b,noiseEnergy D b)=_ from hF,hC,hM,hN,hE]
  have hh : pull D ⬝ᵥ eAll D=carry D ⬝ᵥ D.Mᵀ *ᵥ eAll D := dot_adjoint _ _ _
  rw [hh]
  ring

end
end XuGap.ActualSixPhysicalRows851
#print axioms XuGap.ActualSixPhysicalRows851.dot_adjoint
#print axioms XuGap.ActualSixPhysicalRows851.dot_gram
#print axioms XuGap.ActualSixPhysicalRows851.sixRows_identity
