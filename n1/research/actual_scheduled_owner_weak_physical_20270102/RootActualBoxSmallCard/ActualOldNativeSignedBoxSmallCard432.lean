import ActualOldNativeSignedPhysicalBoxCore432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeFaceSelectorBall851
noncomputable section
variable {N M:ℕ+}
local instance stageBoxN : NeZero N.val:=⟨N.ne_zero⟩
local instance stageBoxM : NeZero M.val:=⟨M.ne_zero⟩
theorem actualOldNativeSignedBoxSmallCard432 (L R:ℕ)(hL:0<L)(hNM:N.val=L*M.val)(hm:1<M.val)
    (h:ActualOldNativeAffineChannel432)(k T δc:ℝ)(hk:0≤k)(hT:0≤T)
    (hStage:T*(k*(6*(L:ℝ)^4*(2*(R:ℝ)+1)^4)+4)≤δc)(q:RegisteredFace M.val):
    k*T*((actualOldNativeSignedFineBox432 (N:=N) L R h q).card:ℝ)+
      T*((actualOldNativeSignedNoiseBox432 h q).card:ℝ)≤δc:=by
  classical
  have hf:((actualOldNativeSignedFineBox432 (N:=N) L R h q).card:ℝ)≤6*(L:ℝ)^4*(2*(R:ℝ)+1)^4:=by
    unfold actualOldNativeSignedFineBox432
    rw [Finset.card_map]
    exact_mod_cast actualOldNativeRegisteredFineBoxRowCard432 L R hL hNM (actualOldNativeAffineRegisteredFaceEquiv432 h q)
  have hb:((actualOldNativeSignedNoiseBox432 h q).card:ℝ)=4:=by
    unfold actualOldNativeSignedNoiseBox432
    rw [Finset.card_map,actualOldNativeCoarseBoundarySetCard432 hm]
    norm_num
  rw [hb]
  have hh:=mul_le_mul_of_nonneg_left hf (mul_nonneg hk hT)
  nlinarith only [hh,hStage]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSignedBoxSmallCard432
