import Step05ActualNativeJointKernelFamily432
import Step05ActualNativeP2PhysicalGramCrossWindow432

/-! Exact original rectangular gauge completion factor L0 has a
Cauchy Gram entry on the same expanding joint tangent physical
cells, under its genuine local entry convergence and weighted caps. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualGeneratedSeedGeometry851
open scoped Matrix BigOperators Topology
open Filter

abbrev RawTopNativeP2RowExpand432(step:ActualOrdinaryHistoryStep)(n:ℕ):=RawTopNativeJointRow432 (rawTopNativeExpandFine432 step n) (rawTopNativeExpandCoarse432 n)
def rawTopNativeP2RowExpandSlot432(step:ActualOrdinaryHistoryStep)(n:ℕ)
    (cut center:RawTopOrdinaryCoordinate432 (rawTopNativeExpandFine432 step n))
    (z:LiftVector)(r:RawTopNativeP2RowCellLabel432 step.L):RawTopNativeP2RowExpand432 step n:=by
  let N:=rawTopNativeExpandFine432 step n
  let M:=rawTopNativeExpandCoarse432 n
  letI:NeZero N.val:=⟨N.ne_zero⟩
  letI:NeZero M.val:=⟨M.ne_zero⟩
  exact (rawTopNativeP2RowCellEquiv432 (hNM:=show N.val=step.L*M.val from rfl) cut center).symm (fun j=>(z j:ZMod M.val),r)

def rawTopNativeP2RowJointExpandEntry432(step:ActualOrdinaryHistoryStep)
    (cut center:∀n:ℕ,RawTopOrdinaryCoordinate432 (rawTopNativeExpandFine432 step n))
    (B:∀n:ℕ,Matrix (RawTopNativeP2RowExpand432 step n) (RawTopNativeJointExpand432 step n) ℝ)
    (x y:LiftVector)(r:RawTopNativeP2RowCellLabel432 step.L)(s:RawTopBlochSlot432 step.L)(d:Fin 3)(n:ℕ):ℝ:=
  B n (rawTopNativeP2RowExpandSlot432 step n (cut n) (center n) x r) (rawTopNativeJointExpandSlot432 step n y s d)

theorem rawTopNativeP2RowGramCauchy432(step:ActualOrdinaryHistoryStep)
    (cut center:∀n:ℕ,RawTopOrdinaryCoordinate432 (rawTopNativeExpandFine432 step n))
    (B:∀n:ℕ,Matrix (RawTopNativeP2RowExpand432 step n) (RawTopNativeJointExpand432 step n) ℝ)
    (ρ K:ℝ)(hρ:0<ρ)(hK:0≤K)
    (hCaps:∀ᶠ n:ℕ in atTop,let N:=rawTopNativeExpandFine432 step n;let M:=rawTopNativeExpandCoarse432 n
      letI:NeZero N.val:=⟨N.ne_zero⟩
      letI:NeZero M.val:=⟨M.ne_zero⟩
      letI:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
      rawTopNativeRectCap432 (rawTopNativeP2RowAnchor432 N M step.L (cut n) (center n))
        (rawTopNativeJointAnchor432 (N:=N) (M:=M) step.L) ρ (B n) K)
    (hB:∀x y r s d,CauchySeq (rawTopNativeP2RowJointExpandEntry432 step cut center B x y r s d))
    (x y:LiftVector)(r s:RawTopBlochSlot432 step.L)(c d:Fin 3)(R:ℕ)
    (hx:∀i,|x i|≤(R:ℤ))(hy:∀i,|y i|≤(R:ℤ)):
    CauchySeq (rawTopNativeJointExpandEntry432 step (fun n=>(B n)ᵀ*B n) x y r s c d):=by
  classical
  let L:=step.L
  have hTail:Tendsto (fun P:ℕ=>2*K*K*Real.exp (-ρ*((P:ℝ)-(R:ℝ)))) atTop (𝓝 0):=by
    have he:Tendsto (fun P:ℕ=>-ρ*((P:ℝ)-(R:ℝ))) atTop atBot:=by
      have hP:Tendsto (fun P:ℕ=>(P:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
      have h:Tendsto (fun P:ℕ=>(P:ℝ)-(R:ℝ)) atTop atTop:=by
        simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-(R:ℝ)) hP
      exact Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hρ) h
    simpa using (Real.tendsto_exp_atBot.comp he).const_mul (2*K*K)
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hsmall:∀ᶠ P:ℕ in atTop,2*K*K*Real.exp (-ρ*((P:ℝ)-(R:ℝ)))<ε/2:=
    (tendsto_order.mp hTail).2 _ (by positivity)
  obtain ⟨P,hP⟩:=eventually_atTop.mp (hsmall.and (eventually_ge_atTop R))
  have hrP:R≤P:=(hP P le_rfl).2
  have htP:2*K*K*Real.exp (-ρ*((P:ℝ)-(R:ℝ)))<ε/2:=(hP P le_rfl).1
  let δ:=ε/(4*(1+K+K))
  have hδ:0<δ:=by unfold δ;positivity
  let H:=RawTopNativeP2RowPhysicalWindow432 L P
  let z:=fun w:H=>rawTopNativeLiftWindowCoord432 P w.1
  have hz(w:H):∀i,|z w i|≤(P:ℤ):=rawTopNativeLiftWindowCoordBound432 P w.1

  have hL(w:H):∃a:ℕ,∀u≥a,∀v≥a,
      dist (rawTopNativeP2RowJointExpandEntry432 step cut center B (z w) x w.2 r c u)
        (rawTopNativeP2RowJointExpandEntry432 step cut center B (z w) x w.2 r c v)<δ:=
    (Metric.cauchySeq_iff.mp (hB (z w) x w.2 r c)) δ hδ
  have hR(w:H):∃a:ℕ,∀u≥a,∀v≥a,
      dist (rawTopNativeP2RowJointExpandEntry432 step cut center B (z w) y w.2 s d u)
        (rawTopNativeP2RowJointExpandEntry432 step cut center B (z w) y w.2 s d v)<δ:=
    (Metric.cauchySeq_iff.mp (hB (z w) y w.2 s d)) δ hδ
  choose a ha using hL
  choose b hb using hR
  obtain ⟨T0,hCap⟩:=eventually_atTop.mp hCaps
  let T:=2*P+1+T0+∑w:H,a w+∑w:H,b w
  refine ⟨T,?_⟩
  intro u hu v hv
  let M:=rawTopNativeExpandCoarse432 u
  let N:=rawTopNativeExpandFine432 step u
  let M':=rawTopNativeExpandCoarse432 v
  let N':=rawTopNativeExpandFine432 step v
  letI:NeZero M.val:=⟨M.ne_zero⟩
  letI:NeZero N.val:=⟨N.ne_zero⟩
  letI:NeZero M'.val:=⟨M'.ne_zero⟩
  letI:NeZero N'.val:=⟨N'.ne_zero⟩
  letI:DecidableEq (RawTopOriginalGaugeSite432 N):=Classical.decEq _
  letI:DecidableEq (RawTopOriginalGaugeSite432 N'):=Classical.decEq _
  letI:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
  letI:PseudoMetricSpace (NativeSite M'.val):=nativeCoarseMetric M'.val
  have hn:2*P<M.val:=by change 2*P<u+1;dsimp [T] at hu;omega
  have hm:2*P<M'.val:=by change 2*P<v+1;dsimp [T] at hv;omega


  let xN:=rawTopNativeJointExpandSlot432 step u x r c
  let xN':=rawTopNativeJointExpandSlot432 step v x r c
  let yN:=rawTopNativeJointExpandSlot432 step u y s d
  let yN':=rawTopNativeJointExpandSlot432 step v y s d
  have hX:=rawTopNativeJointPhysicalFixedPoint432 (N:=N) (M:=M) (step:=step) (hNM:=rfl) P R hn hrP x hx r c
  have hY':=rawTopNativeJointPhysicalFixedPoint432 (N:=N') (M:=M') (step:=step) (hNM:=rfl) P R hm hrP y hy s d
  let e:=rawTopNativeP2RowPhysicalWindowEmbed432 (N:=N) (M:=M) (step:=step) (hNM:=rfl) (cut u) (center u) P hn
  let f:=rawTopNativeP2RowPhysicalWindowEmbed432 (N:=N') (M:=M') (step:=step) (hNM:=rfl) (cut v) (center v) P hm
  have he(w:H):e w=rawTopNativeP2RowExpandSlot432 step u (cut u) (center u) (z w) w.2:=by
    unfold e rawTopNativeP2RowPhysicalWindowEmbed432 rawTopNativeP2RowExpandSlot432
    simp only [Function.Embedding.coeFn_mk,rawTopNativeLiftWindowEmbed432,rawTopNativeLiftedNativeCoord432,z,Prod.eta]
  have hf(w:H):f w=rawTopNativeP2RowExpandSlot432 step v (cut v) (center v) (z w) w.2:=by
    unfold f rawTopNativeP2RowPhysicalWindowEmbed432 rawTopNativeP2RowExpandSlot432
    simp only [Function.Embedding.coeFn_mk,rawTopNativeLiftWindowEmbed432,rawTopNativeLiftedNativeCoord432,z,Prod.eta]
  have hLocalX(w:H):|B u (e w) xN-B v (f w) xN'|≤δ:=by
    rw [he w,hf w]
    have haw:a w≤T:=by
      have h:=Finset.single_le_sum (f:=a) (fun _ _=>Nat.zero_le _) (Finset.mem_univ w)
      unfold T;omega
    exact (ha w u (haw.trans hu) v (haw.trans hv)).le
  have hLocalY(w:H):|B u (e w) yN-B v (f w) yN'|≤δ:=by
    rw [he w,hf w]
    have hbw:b w≤T:=by
      have h:=Finset.single_le_sum (f:=b) (fun _ _=>Nat.zero_le _) (Finset.mem_univ w)
      unfold T;omega
    exact (hb w u (hbw.trans hu) v (hbw.trans hv)).le
  have hxAnchor:dist (0:NativeSite M.val) (rawTopNativeJointAnchor432 (N:=N) (M:=M) step.L xN)≤R:=by
    have hh:=hX.2
    rw [hX.1] at hh
    exact hh
  have hyAnchor:dist (0:NativeSite M'.val) (rawTopNativeJointAnchor432 (N:=N') (M:=M') step.L yN')≤R:=by
    have hh:=hY'.2
    rw [hY'.1] at hh
    exact hh
  have hT0:T0≤T:=by unfold T;omega
  have hh:=rawTopNativeP2PhysicalGramCrossWindow432 (hNM:=rfl) (hNM':=rfl) (cut u) (center u) (cut v) (center v) P hn hm (B u) (B v)
    ρ K R δ hρ.le hδ.le (hCap u (hT0.trans hu)) (hCap v (hT0.trans hv))
    xN yN xN' yN' hxAnchor hyAnchor hLocalX hLocalY
  rw [Real.dist_eq]
  change |((B u)ᵀ*B u) xN yN-((B v)ᵀ*B v) xN' yN'|<ε
  refine hh.trans_lt ?_
  have hδprice:(K+K)*δ<ε/2:=by
    calc
      _≤(1+K+K)*δ:=mul_le_mul_of_nonneg_right (by linarith) hδ.le
      _=ε/4:=by unfold δ;field_simp [show (1+K+K:ℝ)≠0 by positivity] <;> ring
      _<ε/2:=by linarith
  nlinarith
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeP2RowGramCauchy432
