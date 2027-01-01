import ActualOldNativeAffectedSectorProfile432

/-! Pointwise exact original (10.10) sector partition of unity over
every physical fine and noise location, before any integration.
The chosen products are nonnegative for χ in [0,1], and sum to
one. This is not an independence assertion about the interacting
gauge law or an auxiliary probability estimate. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualPhysicalRowPriceBinding851
open scoped BigOperators

theorem actualOldNativeGenericSectorPartition432{ι:Type}[Fintype ι][DecidableEq ι](f:ι→ℝ):
    (∑s:Finset ι,∏i:ι,(if i∈s then 1-f i else f i))=1:=by
  classical
  calc
    _=(∑s:Finset ι,(∏i∈s,(1-f i))*∏i∈sᶜ,f i):=by
      apply Finset.sum_congr rfl
      intro s _
      have hp:(Finset.univ.filter (fun i:ι=>i∈s))=s:=by ext i;simp
      have hn:(Finset.univ.filter (fun i:ι=>i∉s))=sᶜ:=by ext i;simp [Finset.mem_compl]
      rw [Finset.prod_ite,hp,hn]
    _=(∏i:ι,((1-f i)+f i)):=(Fintype.prod_add _ _).symm
    _=1:=by simp

variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
variable (v:ActualPhysicalRowScalars)(U Ubar:Config N.val)(W Q:Config M.val)(cut:ℕ)
variable (χ:ℝ→ℝ)(aF aN:ℝ)

theorem actualOldNativeSectorProductNonneg432
    (Sf:Finset (RegisteredFace N.val))(Sn:Finset (RegisteredBond M.val))
    (hχ:∀z:ℝ,0≤z→0≤χ z∧χ z≤1):
    0≤actualOldNativeOriginalSectorProduct432 S step row v U Ubar W Q cut Sf Sn χ aF aN:=by
  classical
  unfold actualOldNativeOriginalSectorProduct432
  apply mul_nonneg
  · apply Finset.prod_nonneg
    intro p _
    unfold actualOldNativeFineSectorFactor432
    dsimp only
    have hn:=hχ ((chord ((registeredOrdinaryInput S step row v U Ubar W Q cut).fineGroup p)/aF)^2) (sq_nonneg _) 
    split
    · linarith
    · exact hn.1
  · apply Finset.prod_nonneg
    intro p _
    unfold actualOldNativeNoiseSectorFactor432
    dsimp only
    have hn:=hχ ((chord ((registeredOrdinaryInput S step row v U Ubar W Q cut).noiseGroup p)/aN)^2) (sq_nonneg _) 
    split
    · linarith
    · exact hn.1

theorem actualOldNativeOriginalSectorPartition432:
    ∑Sf:Finset (RegisteredFace N.val),∑Sn:Finset (RegisteredBond M.val),
      actualOldNativeOriginalSectorProduct432 S step row v U Ubar W Q cut Sf Sn χ aF aN=1:=by
  classical
  unfold actualOldNativeOriginalSectorProduct432
  simp_rw [←Finset.mul_sum]
  have hN:∑Sn:Finset (RegisteredBond M.val),∏p:RegisteredBond M.val,
      actualOldNativeNoiseSectorFactor432 S step row v U Ubar W Q cut Sn χ aN p=1:=by
    let f:=fun p:RegisteredBond M.val=>χ ((chord ((registeredOrdinaryInput S step row v U Ubar W Q cut).noiseGroup p)/aN)^2)
    have hh:=actualOldNativeGenericSectorPartition432 f
    simpa only [f,actualOldNativeNoiseSectorFactor432] using hh
  rw [hN]
  simp only [mul_one]
  let f:=fun p:RegisteredFace N.val=>χ ((chord ((registeredOrdinaryInput S step row v U Ubar W Q cut).fineGroup p)/aF)^2)
  have hh:=actualOldNativeGenericSectorPartition432 f
  simpa only [f,actualOldNativeFineSectorFactor432] using hh

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeGenericSectorPartition432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSectorProductNonneg432
#print axioms Step17Source.Occupied.Marked.actualOldNativeOriginalSectorPartition432
