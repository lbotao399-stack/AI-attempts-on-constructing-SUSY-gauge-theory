import XuGap.ActualOriginalSpinSeminorm
import XuGap.ActualNativeChargeRaw
noncomputable section
open Real
open scoped InnerProductSpace
namespace XuGap
open ActualUltraPreHilbert
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
def actualPlainCharge (b:Bool) (i:Fin 2):Module.End ℂ S.resolution.smooth:=
  if b then X.fields.susy.bar i else X.fields.susy.Q i
theorem actualPlainCharge_cut (b:Bool) (i:Fin 2) {E:ℝ} (hE:0≤E)
    (v:S.resolution.smooth):
    originalSmoothCut S E (actualPlainCharge X b i v)=
      actualPlainCharge X b i (originalSmoothCut S E v):=by
  apply Subtype.ext
  change S.cut E (actualPlainCharge X b i v)=(actualPlainCharge X b i (originalSmoothCut S E v):H)
  have h:=actualOriginalQ_cut X (fun _=>1) (fun _=>by norm_num) b i 0 E hE v
  simpa [actualOriginalQ,actualPlainCharge] using h
theorem actualSliceCore_commPlainCharge (b:Bool) (i:Fin 2) (j:ℕ) (v:S.resolution.smooth):
    actualSliceCore (S:=S) j (actualPlainCharge X b i v)=
      actualPlainCharge X b i (actualSliceCore (S:=S) j v):=by
  cases j with
  | zero=>
    have h (w:H):actualSliceCore (S:=S) 0 w=originalSmoothCut S 1 w:=by
      apply Subtype.ext
      change S.read (sliceSymbol 0) w=S.cut 1 w
      rw [slice_zero]
      rfl
    rw [h,h,actualPlainCharge_cut X b i (by norm_num)]
  | succ j=>
    let k:=j+1
    have hsym:sliceSymbol k=fun p=>energySymbol ((k:ℝ)+1) p-energySymbol k p:=by
      funext p
      have hk:k≠0:=Nat.succ_ne_zero j
      by_cases hp:p.1≤k
      · have h:p.1≤(k:ℝ)+1:=by linarith
        simp [energySymbol,sliceSymbol,hp,h,hk,not_lt_of_ge hp]
      · simp [energySymbol,sliceSymbol,hp,hk,lt_of_not_ge hp]
    have h (w:H):actualSliceCore (S:=S) k w=
        originalSmoothCut S ((k:ℝ)+1) w-originalSmoothCut S k w:=by
      apply Subtype.ext
      change S.read (sliceSymbol k) w=S.cut ((k:ℝ)+1) w-S.cut k w
      rw [hsym,S.sub (energySymbol_bounded _) (energySymbol_bounded _)]
      rfl
    change actualSliceCore (S:=S) k (actualPlainCharge X b i v)=
      actualPlainCharge X b i (actualSliceCore (S:=S) k v)
    rw [h,h,map_sub,actualPlainCharge_cut X b i (by positivity),
      actualPlainCharge_cut X b i (by positivity)]
theorem actualPlainCharge_semiregular (b:Bool) (i:Fin 2):
    ActualSeminormRegular S (actualPlainCharge X b i):=by
  intro m
  refine ⟨m+1,4,by norm_num,fun v=>?_⟩
  apply S.resolution.pieces.least
  intro j
  have he:0≤(j:ℝ)+1:=by positivity
  have hfix:S.cut ((j:ℝ)+1) (actualSliceCore (S:=S) j v)=
      (actualSliceCore (S:=S) j v:H):=
    congrArg Subtype.val (actualSliceCore_fixedUpper X j v)
  have hb:=actualOriginalQ_band X (fun _=>1) (fun _=>by norm_num) b i 0 ((j:ℝ)+1) he
    (actualSliceCore (S:=S) j v) (by simpa using hfix)
  have hb':‖actualPlainCharge X b i (actualSliceCore (S:=S) j v)‖≤
      2*(1+((j:ℝ)+1))*‖actualSliceCore (S:=S) j v‖:=by
    simpa [actualOriginalQ,actualPlainCharge] using hb
  change (1+(j:ℝ))^m*‖(actualSliceCore (S:=S) j (actualPlainCharge X b i v):H)‖≤_
  rw [actualSliceCore_commPlainCharge X]
  have hcoef : 2*(1+((j:ℝ)+1))≤4*(1+j):=by linarith [Nat.cast_nonneg (α:=ℝ) j]
  calc
    _ ≤ (1+(j:ℝ))^m*(2*(1+((j:ℝ)+1))*‖actualSliceCore (S:=S) j v‖):=
      mul_le_mul_of_nonneg_left hb' (by positivity)
    _ ≤ (1+(j:ℝ))^m*(4*(1+j)*‖actualSliceCore (S:=S) j v‖):=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)) (by positivity)
    _ = 4*((1+(j:ℝ))^(m+1)*‖actualSliceCore (S:=S) j v‖):=by rw [pow_succ];ring
    _ ≤ _:=mul_le_mul_of_nonneg_left (S.resolution.pieces.dom (m+1) j v) (by norm_num)
#print axioms XuGap.actualPlainCharge_cut
#print axioms XuGap.actualSliceCore_commPlainCharge
#print axioms XuGap.actualPlainCharge_semiregular
end XuGap
