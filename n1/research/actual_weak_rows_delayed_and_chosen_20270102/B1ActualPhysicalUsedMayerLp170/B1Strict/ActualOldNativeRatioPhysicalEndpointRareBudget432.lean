import ActualOldNativeRatioEndpointRootHit432
import ActualOldNativeRatioRootMassFromDegree432
import ActualOldNativeRatioRareCoverSum432
/-! Actual complete physical endpoint hit budget, no volume factor.
One fixed original active coordinate's full physical read count
prices every linear label and all ordered quadratic depths using
same actual half-weight row/col caps and mandatory first E. -/
namespace Step17Source.Occupied.Marked
open Matrix XuGap.ActualRowColQuadratic851 XuGap.ActualRatioHalfWeightChain851 XuGap.ActualPhysicalWindowResidual851
open scoped Matrix BigOperators
noncomputable section
variable {G I:Type}[Fintype G][DecidableEq G][Fintype I][DecidableEq I]
variable [DecidableEq (RatioLabel G I)]
set_option maxHeartbeats 2000000
theorem actualOldNativeRatioPhysicalEndpointRareBudget432(A:Matrix G G ℝ)(O:NativeWindowRoster G)
    (j:G→ℝ)(β:ℂ)(y C:ℝ)(hy:0<y)(hC:0≤C)(hβ:‖β‖≤C*y)
    (loc:I↪G)(dist:G→G→ℝ)(η δ a:ℝ)(hη:0≤η)(hδ:0≤δ)(hδsmall:δ≤1/4)(ha:0≤a)(hd:∀i j,0≤dist i j)
    (hEr:rowCap (halfWeight dist η (A*actualSymCovariance A O-1)) δ)
    (hEc:colCap (halfWeight dist η (A*actualSymCovariance A O-1)) δ)
    (hAr:rowCap (halfWeight dist η A) a)(hAc:colCap (halfWeight dist η A) a)
    (F:Finset (RatioLabel G I))(i:I):
    let b:=ratioPrice A O j β (Real.sqrt y)⁻¹ loc
    actualOldNativeRatioEndpointHit432 F b i≤b (.linear i)+6*δ*Real.sqrt (C/2)*a:=by
  intro b
  let f:=fun l:RatioLabel G I=>b l*((ratioFullReads loc l).count (loc i):ℝ)
  have hf(l:RatioLabel G I):0≤f l:=mul_nonneg (Real.sqrt_nonneg _) (by positivity)
  have hlin:(∑k:I,f (.linear k))≤b (.linear i):=by
    rw [Finset.sum_eq_single i]
    · simp [f,ratioFullReads]
    · intro k _ hk
      simp [f,ratioFullReads,hk,loc.injective.eq_iff]
    · simp
  let k:=fun n:ℕ=>((n:ℝ)+3)*δ^(n+1)*(Real.sqrt (C/2)*a)
  have hquad(n:ℕ):(∑i':I,∑j':I,∑x:G,∑p:Fin n→G,f (.quadratic i' j' x (List.ofFn p)))≤k n:=by
    have h:=actualOldNativeRatioComplexAllVertexMass432 A O j β y C hy hC hβ loc dist η δ a hη hδ ha hd
      hEr hEc hAr hAc n (loc i)
    have hReindex(i' j':I):
        (∑l:Fin (n+1)→G,actualOldNativeRatioVertexHitCount432 (loc i) (loc i') (loc j') (List.ofFn l)*
          b (.quadratic i' j' (l 0) (List.ofFn (fun t:Fin n=>l t.succ))))=
        ∑x:G,∑p:Fin n→G,f (.quadratic i' j' x (List.ofFn p)):=by
      rw [←Equiv.sum_comp (Fin.consEquiv (fun _:Fin (n+1)=>G)),Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro p _
      rw [List.ofFn_succ]
      change actualOldNativeRatioVertexHitCount432 (loc i) (loc i') (loc j') (x::List.ofFn p)*b (.quadratic i' j' x (List.ofFn p))=_
      rw [actualOldNativeRatioFullReadsHitCount432]
      unfold f ratioFullReads
      ring
    change (∑i':I,∑j':I,∑l:Fin (n+1)→G,actualOldNativeRatioVertexHitCount432 (loc i) (loc i') (loc j') (List.ofFn l)*
          b (.quadratic i' j' (l 0) (List.ofFn (fun t:Fin n=>l t.succ))))≤_ at h
    simp_rw [hReindex] at h
    exact h.trans_eq (by dsimp [k];ring)
  have hrare:=actualOldNativeRatioRareCoverSum432 δ (Real.sqrt (C/2)*a) 0 0 hδ (by positivity) (by simpa using hδsmall)
  simp only [zero_mul,mul_zero,Real.exp_zero,mul_one] at hrare
  have hks:Summable k:=hrare.1
  have hkt:(∑'n,k n)≤6*δ*Real.sqrt (C/2)*a:=hrare.2.trans_eq (by ring)
  obtain ⟨hs,hall⟩:=actualOldNativeRatioRootMassFromDegree432 f hf (b (.linear i)) k hks hlin hquad
  have hF:=actualOldNativeRatioEndpointHitFullRead432 F b (fun _ _=>Real.sqrt_nonneg _) loc i
  exact hF.trans ((hs.sum_le_tsum F (fun l _=>hf l)).trans (hall.trans (add_le_add le_rfl hkt)))
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioPhysicalEndpointRareBudget432
