import ActualOldNativeBareCappedPowerRows432
import ActualOldNativeBareBlockStaticQuarter432
import ActualOldNativeColorPathRowColPrice432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators Matrix ENNReal
noncomputable section
set_option quotPrecheck false
variable {n:ℕ}[NeZero n]{Read:Type}

theorem actualOldNativeBareBlockRowPriceRead432(A:Op n)(rad:ℕ)(rm:Link n→List Read)(stride:ℕ)(a:ℝ)
    (i:ActualOldNativeSpinSite432 n×Fin 3):
    actualOldNativeColorPathRowPrice432 (actualOldNativeBarePhysicalBlockBank432 A rad rm stride a) i=
      ENNReal.ofReal (Real.exp (a*(stride:ℝ)*(32*(2*rad+5:ℕ)^4:ℝ))*
        ∑j:Slot n,‖A (i.1.1,i.1.2,i.2) j‖):=by
  let w:=Real.exp (a*(stride:ℝ)*(32*(2*rad+5:ℕ)^4:ℝ))
  unfold actualOldNativeColorPathRowPrice432 actualOldNativeColorPathMatrixPrice432 actualOldNativeColorPathEntryPrice432
  change (∑'j:ActualOldNativeSpinSite432 n×Fin 3,∑'p:Unit,
    ENNReal.ofReal (w*‖A (i.1.1,i.1.2,i.2) (j.1.1,j.1.2,j.2)‖))=_
  simp only [tsum_fintype,Fintype.sum_unique]
  rw [←ENNReal.ofReal_sum_of_nonneg (fun j _=>mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)),←Finset.mul_sum]
  congr 2
  simp only [Fintype.sum_prod_type]
  <;> rw [Finset.sum_comm]
theorem actualOldNativeBareBlockColPriceRead432(A:Op n)(rad:ℕ)(rm:Link n→List Read)(stride:ℕ)(a:ℝ)
    (j:ActualOldNativeSpinSite432 n×Fin 3):
    actualOldNativeColorPathColPrice432 (actualOldNativeBarePhysicalBlockBank432 A rad rm stride a) j=
      ENNReal.ofReal (Real.exp (a*(stride:ℝ)*(32*(2*rad+5:ℕ)^4:ℝ))*
        ∑i:Slot n,‖A i (j.1.1,j.1.2,j.2)‖):=by
  let w:=Real.exp (a*(stride:ℝ)*(32*(2*rad+5:ℕ)^4:ℝ))
  unfold actualOldNativeColorPathColPrice432 actualOldNativeColorPathMatrixPrice432 actualOldNativeColorPathEntryPrice432
  change (∑'i:ActualOldNativeSpinSite432 n×Fin 3,∑'p:Unit,
    ENNReal.ofReal (w*‖A (i.1.1,i.1.2,i.2) (j.1.1,j.1.2,j.2)‖))=_
  simp only [tsum_fintype,Fintype.sum_unique]
  rw [←ENNReal.ofReal_sum_of_nonneg (fun i _=>mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)),←Finset.mul_sum]
  congr 2
  simp only [Fintype.sum_prod_type]
  <;> rw [Finset.sum_comm]

theorem actualOldNativeBareCappedBlockQuarter432:
    ∃a0:ℝ,0<a0∧∀(a:ℝ),0≤a→a≤a0→
      ∀{n:ℕ}[NeZero n]{Read:Type}(U:Config n)(cut:NativeSite n)(rm:Link n→List Read),
      let k:=actualOldNativeBareBlockLength432
      let D:=actualOldNativeBarePhysicalBlockBank432 (actualOldNativeBareCutCappedPower432 cut U k) (2*k) rm 1 a
      (∀i,actualOldNativeColorPathRowPrice432 D i≤1/4)∧
      (∀j,actualOldNativeColorPathColPrice432 D j≤1/4):=by
  let k:=actualOldNativeBareBlockLength432
  let W:ℝ:=(32*(4*k+5:ℕ)^4:ℝ)
  have hW:0<W:=by dsimp [W];positivity
  let a0:=Real.log 2/W
  have ha0:0<a0:=div_pos (Real.log_pos (by norm_num)) hW
  refine ⟨a0,ha0,?_⟩
  intro a ha ha' n hn Read U cut rm
  have hw:Real.exp (a*1*(32*(2*(2*k)+5:ℕ)^4:ℝ))≤2:=by
    have he:(32*(2*(2*k)+5:ℕ)^4:ℝ)=W:=by dsimp [W];norm_cast
    rw [mul_one,he,←Real.exp_log (by norm_num : (0:ℝ)<2)]
    apply Real.exp_le_exp.mpr
    exact (le_div_iff₀ hW).mp ha'
  let D:=actualOldNativeBareCutCappedPower432 cut U k
  have he:(1/4:ℝ≥0∞)=ENNReal.ofReal (1/4:ℝ):=by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<4)];norm_num
  constructor
  · intro i
    change actualOldNativeColorPathRowPrice432 (actualOldNativeBarePhysicalBlockBank432 D (2*k) rm 1 a) i≤_
    rw [actualOldNativeBareBlockRowPriceRead432,he]
    apply ENNReal.ofReal_le_ofReal
    simp only [Nat.cast_one]
    calc
      _ ≤ 2*(96*(4*(k:ℝ)+1)^4*actualOldNativeBareBlockRho432^k):=
        mul_le_mul hw (actualOldNativeBareCappedPowerRow432 cut U k i.1.1 (i.1.2,i.2))
          (Finset.sum_nonneg (fun j _=>norm_nonneg _)) (by norm_num)
      _≤(1/4:ℝ):=by
        have h:=actualOldNativeBareBlockStaticQuarter432
        change 96*(4*(k:ℝ)+1)^4*actualOldNativeBareBlockRho432^k≤1/8 at h
        linarith
  · intro j
    change actualOldNativeColorPathColPrice432 (actualOldNativeBarePhysicalBlockBank432 D (2*k) rm 1 a) j≤_
    rw [actualOldNativeBareBlockColPriceRead432,he]
    apply ENNReal.ofReal_le_ofReal
    simp only [Nat.cast_one]
    calc
      _ ≤ 2*(96*(4*(k:ℝ)+1)^4*actualOldNativeBareBlockRho432^k):=
        mul_le_mul hw (actualOldNativeBareCappedPowerCol432 cut U k j.1.1 (j.1.2,j.2))
          (Finset.sum_nonneg (fun i _=>norm_nonneg _)) (by norm_num)
      _≤(1/4:ℝ):=by
        have h:=actualOldNativeBareBlockStaticQuarter432
        change 96*(4*(k:ℝ)+1)^4*actualOldNativeBareBlockRho432^k≤1/8 at h
        linarith
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeBareCappedBlockQuarter432
