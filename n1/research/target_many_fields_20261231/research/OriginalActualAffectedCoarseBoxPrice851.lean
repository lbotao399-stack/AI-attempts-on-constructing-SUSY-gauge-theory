import OriginalActualAffectedOwnedPathPrice851
import OriginalActualAffectedNativeCoarseSource851
import OriginalActualVeryLargeSeedPrice851

/-! Original (10.5),(10.14) coarse vector and Box comparison: actual
coarse native direct/ell_c path coefficient to the true Box fine
plaquettes and boundary noise bonds. Strong physical sources in
the same owner counted once. The true per-box curvature comparison
is the all-array Lemma10.1 supplier, not a weak-field assumption. -/
namespace XuGap.ActualAffectedCoarseBoxPrice851
open ActualPhysicalRowPriceBinding851 ActualNativeCurvatureChord851 ActualSixPhysicalRows851
 ActualAffectedNativeCoarseSource851 ActualAffectedOwnedPathPrice851 ActualVeryLargeSeedPrice851
 ActualCompleteFineReserve851
open scoped BigOperators Matrix
noncomputable section
variable {F B C K:Type}[Fintype F][Fintype B][Fintype C][Fintype K][DecidableEq F][DecidableEq B][DecidableEq C]
 {n m:ℕ}[NeZero n][NeZero m]
variable (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))

def fineBoxCoef (box:C→Finset F)(k:ℝ)(p:F)(z:C×Fin 3):ℝ:=if p∈box z.1 then k else 0
def noiseBoxCoef (bd:C→Finset B)(b:B)(z:C×Fin 3):ℝ:=if b∈bd z.1 then 1 else 0

def fineBoxValue (box:C→Finset F)(k:ℝ)(z:C×Fin 3):ℝ:=∑ p∈box z.1,k*chord (X.fineGroup p)
def noiseBoxValue (bd:C→Finset B)(z:C×Fin 3):ℝ:=∑ b∈bd z.1,chord (X.noiseGroup b)

omit [Fintype B] [Fintype C] [Fintype K] [DecidableEq B] [DecidableEq C] [NeZero m] in
theorem actualFineBoxSource (box:C→Finset F)(k:ℝ)(hk:0≤k)(z:C×Fin 3):
    |fineBoxValue X box k z|≤∑ p:F,|fineBoxCoef box k p z| * chord (X.fineGroup p):=by
  classical
  unfold fineBoxValue fineBoxCoef
  have h0:0≤∑ p∈box z.1,k*chord (X.fineGroup p):=Finset.sum_nonneg (fun p _=>mul_nonneg hk (Real.sqrt_nonneg _))
  rw [abs_of_nonneg h0]
  simp only [apply_ite abs,abs_of_nonneg hk,abs_zero,ite_mul,zero_mul,←Finset.sum_filter]
  have he:(Finset.univ:Finset F).filter (fun p=>p∈box z.1)=box z.1:=by ext p; simp
  rw [he]

omit [Fintype F] [Fintype C] [Fintype K] [DecidableEq F] [DecidableEq C] [NeZero n] [NeZero m] in
theorem actualNoiseBoxSource (bd:C→Finset B)(z:C×Fin 3):
    |noiseBoxValue X bd z|≤∑ b:B,|noiseBoxCoef bd b z| * chord (X.noiseGroup b):=by
  classical
  unfold noiseBoxValue noiseBoxCoef
  have h0:0≤∑ b∈bd z.1,chord (X.noiseGroup b):=Finset.sum_nonneg (fun b _=>Real.sqrt_nonneg _)
  rw [abs_of_nonneg h0]
  simp only [apply_ite abs,abs_one,abs_zero,ite_mul,zero_mul,one_mul,←Finset.sum_filter]
  have he:(Finset.univ:Finset B).filter (fun b=>b∈bd z.1)=bd z.1:=by ext b; simp
  rw [he]

omit [Fintype K] [DecidableEq C] in
/-- General actual coarse positive source comparison on the true
physical assigned target list. The coefficient P is the literal
coarseCoef on doubled coarse coordinates; the same lemma also
receives the direct identity column for a coarse chord row. -/
theorem actualCoarseBoxTransport {J:Type}(A:Finset J)(Af:Finset F)(Ab:Finset B)
    (P:(C×Fin 3)→J→ℝ)(source:J→ℝ)(box:C→Finset F)(bd:C→Finset B)(k W Brow Bcol Lfr Lfc Lnr Lnc:ℝ)
    (hk:0≤k)(hW:0≤W)(ht:0≤X.t)(hBr:0≤Brow)(hBc:0≤Bcol)(hLfr:0≤Lfr)(hLfc:0≤Lfc)(hLnr:0≤Lnr)(hLnc:0≤Lnc)
    (hSource:∀ j∈A,|source j|≤∑ z:C×Fin 3,|P z j| * chord (X.coarseGroup z.1))
    (hBox:∀ z:C×Fin 3,chord (X.coarseGroup z.1)≤fineBoxValue X box k z+noiseBoxValue X bd z)
    (hProw:∀ j∈A,∑ z:C×Fin 3,|P z j|≤Brow)(hPcol:∀ z:C×Fin 3,∑ j∈A,|P z j|≤Bcol)
    (hFr:∀ z:C×Fin 3,∑ p:F,|fineBoxCoef box k p z|≤Lfr)
    (hFc:∀ p∈Af,X.t<chord (X.fineGroup p) → ∑ z:C×Fin 3,|fineBoxCoef box k p z|≤Lfc)
    (hNr:∀ z:C×Fin 3,∑ b:B,|noiseBoxCoef bd b z|≤Lnr)
    (hNc:∀ b∈Ab,2*W*X.t<chord (X.noiseGroup b) → ∑ z:C×Fin 3,|noiseBoxCoef bd b z|≤Lnc)
    (hPathF:∀ j∈A,∀ p:F,p∉Af→X.t<chord (X.fineGroup p) → ∀ z:C×Fin 3,P z j=0 ∨ fineBoxCoef box k p z=0)
    (hPathN:∀ j∈A,∀ b:B,b∉Ab→2*W*X.t<chord (X.noiseGroup b) → ∀ z:C×Fin 3,P z j=0 ∨ noiseBoxCoef bd b z=0):
    (∑ j∈A,|source j|)≤
      X.t*(Brow*Lfr)*(A.card:ℝ)+(Bcol*Lfc)*(∑ p∈S X∩Af,chord (X.fineGroup p))+
      (2*W*X.t)*(Brow*Lnr)*(A.card:ℝ)+(Bcol*Lnc)*(∑ b∈veryNoise X Ab (2*W*X.t),chord (X.noiseGroup b)):=by
  classical
  have hf:=actualOwnedAffectedPrice P (fineBoxCoef box k) A Af (fineBoxValue X box k)
    (fun p:F=>chord (X.fineGroup p)) X.t Brow Bcol Lfr Lfc ht hBr hBc hLfr hLfc
    (fun _=>Real.sqrt_nonneg _) (actualFineBoxSource X box k hk) hProw hPcol hFr hFc hPathF
  have hn:=actualOwnedAffectedPrice P (noiseBoxCoef bd) A Ab (noiseBoxValue X bd)
    (fun b:B=>chord (X.noiseGroup b)) (2*W*X.t) Brow Bcol Lnr Lnc (by positivity) hBr hBc hLnr hLnc
    (fun _=>Real.sqrt_nonneg _) (actualNoiseBoxSource X bd) hProw hPcol hNr hNc hPathN
  have hs:Af.filter (fun p=>X.t<chord (X.fineGroup p))=S X∩Af:=by
    ext p; simp [S,ActualFailedSelectorWitnessPrice851.strong,and_comm]
  rw [hs] at hf
  change _≤(2*W*X.t)*(Brow*Lnr)*(A.card:ℝ)+(Bcol*Lnc)*(∑ b∈veryNoise X Ab (2*W*X.t),chord (X.noiseGroup b)) at hn
  calc
    _≤∑ j∈A,∑ z:C×Fin 3,|P z j| * chord (X.coarseGroup z.1):=Finset.sum_le_sum hSource
    _≤∑ j∈A,∑ z:C×Fin 3,|P z j| * (|fineBoxValue X box k z|+|noiseBoxValue X bd z|):=by
      apply Finset.sum_le_sum
      intro j _
      exact Finset.sum_le_sum (fun z _=>mul_le_mul_of_nonneg_left ((hBox z).trans (add_le_add (le_abs_self _) (le_abs_self _))) (abs_nonneg _))
    _≤_:=by simp only [mul_add,Finset.sum_add_distrib]; linarith only [hf,hn]

end
end XuGap.ActualAffectedCoarseBoxPrice851
#print axioms XuGap.ActualAffectedCoarseBoxPrice851.actualFineBoxSource
#print axioms XuGap.ActualAffectedCoarseBoxPrice851.actualNoiseBoxSource
#print axioms XuGap.ActualAffectedCoarseBoxPrice851.actualCoarseBoxTransport
