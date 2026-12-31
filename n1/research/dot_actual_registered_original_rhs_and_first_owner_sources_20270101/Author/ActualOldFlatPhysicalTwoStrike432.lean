import ActualOldOrdinaryUncutFlatLinearRows432

/-! Algebraic two-strike bounds on the literal current raw matrices
and actual uncut flat old row matrices. Short local path errors and
complete omitted tails enter rooted sums, not an arbitrary local
Gram. Exact flat physical transfer/Gram rebind has named receipt
on these actual definitions. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSixPhysicalRows851
noncomputable section
open scoped BigOperators Matrix

theorem actualOldGramTwoStrike432{I J:Type}[Fintype I][Fintype J]
    (A B:Matrix I J ℝ)(q:J)(C D R E:ℝ)
    (hC:0≤C)(hR:0≤R)(hE:0≤E)
    (hCol:∑i,|A i q|≤C)(hDiffCol:∑i,|A i q-B i q|≤D)
    (hRflat:∀i,∑j,|B i j|≤R)
    (hLocalDiff:∀i,A i q≠0→∑j,|A i j-B i j|≤E):
    ∑j,|(Aᵀ*A-Bᵀ*B) q j|≤C*E+D*R:=by
  have hOne:∀j:J,(Aᵀ*A-Bᵀ*B) q j=
      ∑i,(A i q*(A i j-B i j)+(A i q-B i q)*B i j):=by
    intro j
    simp only [Matrix.sub_apply,Matrix.mul_apply,Matrix.transpose_apply,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  calc
    _≤∑j,∑i,(|A i q|*|A i j-B i j|+|A i q-B i q|*|B i j|):=by
      apply Finset.sum_le_sum
      intro j _
      rw [hOne]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro i _
      exact (abs_add_le _ _).trans_eq (by rw [abs_mul,abs_mul])
    _=∑i,(|A i q|*(∑j,|A i j-B i j|)+|A i q-B i q|*(∑j,|B i j|)):=by
      rw [Finset.sum_comm]
      simp [Finset.sum_add_distrib,Finset.mul_sum]
    _≤∑i,(|A i q|*E+|A i q-B i q|*R):=by
      apply Finset.sum_le_sum
      intro i _
      apply add_le_add
      · by_cases hz:A i q=0
        · simp [hz]
        · exact mul_le_mul_of_nonneg_left (hLocalDiff i hz) (abs_nonneg _)
      · exact mul_le_mul_of_nonneg_left (hRflat i) (abs_nonneg _)
    _=(∑i,|A i q|)*E+(∑i,|A i q-B i q|)*R:=by
      simp [Finset.sum_add_distrib,Finset.sum_mul]
    _≤_:=add_le_add (mul_le_mul_of_nonneg_right hCol hE)
      (mul_le_mul_of_nonneg_right hDiffCol hR)

variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "F" => RegisteredFace N.val
local notation "B" => RegisteredBond M.val
local notation "C" => RegisteredFace M.val
local notation "K" => RegisteredComplement M.val
local notation "In" => Input (n:=N.val)(m:=M.val)(F:=F)(B:=B)(C:=C)(K:=K)
variable (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
local notation "M0" => actualOldUncutFlatM432 (N:=N)(M:=M) steps step row
local notation "N0" => actualOldUncutFlatN432 (N:=N)(M:=M) steps step row
variable (X:In)
variable (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(A:FirstStationaryPotential N)(B0:FirstStationaryPotential M)
local notation "e0" => actualOldUncutFlatFineLinear432 steps step row data cutF cutC A B0
local notation "e0c" => actualOldUncutFlatCoarseLinear432 steps step row cutC B0

theorem actualOldFlatPhysicalMismatch432(q:CC C)
    (hTransfer:M0ᵀ *ᵥ e0=e0c)
    (C0 E0 D0 R0 P0:ℝ)(hE0:0≤E0)(hR0:0≤R0)
    (hCol:∑p:InputRow F B,|X.M p q|≤C0)
    (hDiffCol:∑p:InputRow F B,|X.M p q-M0 p q|≤D0)
    (hFlat:∀p,|e0 p|≤E0)
    (hLocal:∀p,X.M p q≠0→|eAll X.eval p-e0 p|≤R0)
    (hCoarse:|X.eval.coarse q-e0c q|≤P0):
    |(X.Mᵀ *ᵥ eAll X.eval) q-X.eval.coarse q|≤D0*E0+C0*R0+P0:=by
  have he:(X.Mᵀ *ᵥ eAll X.eval) q-X.eval.coarse q=
      (∑p,(X.M p q-M0 p q)*e0 p)+(∑p,X.M p q*(eAll X.eval p-e0 p))+(e0c q-X.eval.coarse q):=by
    rw [←hTransfer]
    simp only [Matrix.mulVec,Matrix.transpose_apply,dotProduct,←Finset.sum_sub_distrib,
      ←Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [he]
  have h1:|(∑p,(X.M p q-M0 p q)*e0 p)|≤D0*E0:=by
    calc
      _≤∑p,|(X.M p q-M0 p q)*e0 p|:=Finset.abs_sum_le_sum_abs _ _
      _≤∑p,|X.M p q-M0 p q|*E0:=by
        apply Finset.sum_le_sum
        intro p _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hFlat p) (abs_nonneg _)
      _≤_:=by rw [←Finset.sum_mul];exact mul_le_mul_of_nonneg_right hDiffCol hE0
  have h2:|(∑p,X.M p q*(eAll X.eval p-e0 p))|≤C0*R0:=by
    calc
      _≤∑p,|X.M p q*(eAll X.eval p-e0 p)|:=Finset.abs_sum_le_sum_abs _ _
      _≤∑p,|X.M p q|*R0:=by
        apply Finset.sum_le_sum
        intro p _
        by_cases h:X.M p q=0
        · simp [h]
        · rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hLocal p h) (abs_nonneg _)
      _≤_:=by rw [←Finset.sum_mul];exact mul_le_mul_of_nonneg_right hCol hR0
  have h3:|e0c q-X.eval.coarse q|≤P0:=by rwa [abs_sub_comm]
  exact ((abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)).trans
    (add_le_add (add_le_add h1 h2) h3)

theorem actualOldFlatPhysicalDefect432(q:CC C)
    (hGram:M0ᵀ*M0+N0ᵀ*N0=1)
    (CM DM RM EM CN DN RN EN:ℝ)
    (hCM:0≤CM)(hRM:0≤RM)(hEM:0≤EM)(hCN:0≤CN)(hRN:0≤RN)(hEN:0≤EN)
    (hMCol:∑p,|X.M p q|≤CM)(hMDiff:∑p,|X.M p q-M0 p q|≤DM)
    (hMFlat:∀p,∑j,|M0 p j|≤RM)
    (hMLocal:∀p,X.M p q≠0→∑j,|X.M p j-M0 p j|≤EM)
    (hNCol:∑p,|X.N p q|≤CN)(hNDiff:∑p,|X.N p q-N0 p q|≤DN)
    (hNFlat:∀p,∑j,|N0 p j|≤RN)
    (hNLocal:∀p,X.N p q≠0→∑j,|X.N p j-N0 p j|≤EN):
    ∑j,|defectMatrix X.eval q j|≤CM*EM+DM*RM+CN*EN+DN*RN:=by
  have hm:=actualOldGramTwoStrike432 X.M M0 q CM DM RM EM hCM hRM hEM hMCol hMDiff hMFlat hMLocal
  have hn:=actualOldGramTwoStrike432 X.N N0 q CN DN RN EN hCN hRN hEN hNCol hNDiff hNFlat hNLocal
  have he:∀j,defectMatrix X.eval q j= -(X.Mᵀ*X.M-M0ᵀ*M0) q j-(X.Nᵀ*X.N-N0ᵀ*N0) q j:=by
    intro j
    unfold defectMatrix
    rw [←hGram]
    simp only [Matrix.sub_apply,Matrix.add_apply]
    ring
  calc
    _≤∑j,(|(X.Mᵀ*X.M-M0ᵀ*M0) q j|+|(X.Nᵀ*X.N-N0ᵀ*N0) q j|):=by
      apply Finset.sum_le_sum
      intro j _
      rw [he]
      exact (abs_sub _ _).trans_eq (by rw [abs_neg])
    _≤_:=by rw [Finset.sum_add_distrib];linarith
end
end Step17Source.Occupied.Marked
