import ActualOldNativeAllChannelAnchorShell432

/-! Exact actual reconstructed anchor envelope converts to full
weighted row and column masses using the original 384-channel
label injection. Same physical coordinates, no volume factor. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeInverseShell851 XuGap.Sprint19
open scoped BigOperators
noncomputable section
variable (N M:ℕ+)(L:ℕ)
local instance b1Aff432N3 : NeZero N.val:=⟨N.ne_zero⟩
local instance b1Aff432M3 : NeZero M.val:=⟨M.ne_zero⟩
local instance b1Aff432Metric3 : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Row"=>ActualOldNativeAllChannelInputRow432 N M
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
local notation "Ra"=>actualOldNativeAllChannelRowAnchor432 N M L
local notation "Ca"=>actualOldNativePhysicalColumnAnchor432 N M L

theorem actualOldNativeAnchorEnvelopeToWeightedCaps432(hL:0<L)(hNM:N.val=L*M.val)
    (A:Rows Col Row)(lam ρ K:ℝ)(hρ:0≤ρ)(hlamρ:ρ<lam)(hK:0≤K)
    (hp:∀a:Row,∀q:Col,|A.L a q|≤K*Real.exp (-lam*dist (Ra a) (Ca q))):
    let B:=K*(384*(36*(L:ℝ)^4+12))*nativeShellConstant (lam-ρ)
    0≤B∧
      (∀a:Row,∑q:Col,|A.L a q| *Real.exp (ρ*dist (Ra a) (Ca q))≤B)∧
      (∀q:Col,∑a:Row,|A.L a q| *Real.exp (ρ*dist (Ra a) (Ca q))≤B):=by
  intro B
  have hs:0≤nativeShellConstant (lam-ρ):=by unfold nativeShellConstant;positivity
  have hB:0≤B:=by unfold B;positivity
  have hδ:0<lam-ρ:=by linarith
  have he(a:Row)(q:Col):
      |A.L a q| *Real.exp (ρ*dist (Ra a) (Ca q))≤
        K*Real.exp (-(lam-ρ)*dist (Ra a) (Ca q)):=by
    refine (mul_le_mul_of_nonneg_right (hp a q) (Real.exp_nonneg _)).trans_eq ?_
    rw [mul_assoc,←Real.exp_add]
    congr 1
    all_goals ring_nf
  refine ⟨hB,?_,?_⟩
  · intro a
    calc
      _≤∑q:Col,K*Real.exp (-(lam-ρ)*dist (Ra a) (Ca q)):=Finset.sum_le_sum fun q _=>he a q
      _=K*∑q:Col,Real.exp (-(lam-ρ)*dist (Ra a) (Ca q)):=by rw [Finset.mul_sum]
      _≤K*(12*(L:ℝ)^4*nativeShellConstant (lam-ρ)):=
        mul_le_mul_of_nonneg_left (actualOldNativePhysicalColumnAnchorShell432 N M L hL hNM (lam-ρ) hδ (Ra a)) hK
      _≤B:=by
        unfold B
        have hcard:12*(L:ℝ)^4≤384*(36*(L:ℝ)^4+12):=by linarith [show 0≤(L:ℝ)^4 by positivity]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard hs) hK).trans_eq (by ring)
  · intro q
    calc
      _≤∑a:Row,K*Real.exp (-(lam-ρ)*dist (Ra a) (Ca q)):=Finset.sum_le_sum fun a _=>he a q
      _=K*∑a:Row,Real.exp (-(lam-ρ)*dist (Ra a) (Ca q)):=by rw [Finset.mul_sum]
      _≤K*((384*(36*(L:ℝ)^4+12))*nativeShellConstant (lam-ρ)):=
        mul_le_mul_of_nonneg_left (actualOldNativeAllChannelRowAnchorShell432 N M L hL hNM (lam-ρ) hδ (Ca q)) hK
      _=B:=by unfold B;ring

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnchorEnvelopeToWeightedCaps432
