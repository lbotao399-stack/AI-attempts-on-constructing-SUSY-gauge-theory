import Step05ActualNativeGaugeJointFamily432

/-! Genuine expanding actual physical gauge-to-joint finite products
are Cauchy at every fixed lifted physical cell label under their true
weighted caps and pointwise finite matrix entry convergence. -/
set_option maxHeartbeats 2000000
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualGeneratedSeedGeometry851
open scoped Matrix BigOperators Topology
open Filter
theorem rawTopNativeGaugeJointProductEventuallyCauchy432(step:ActualOrdinaryHistoryStep)
    (A:∀n:ℕ,Matrix (RawTopNativeGaugeExpand432 step n) (RawTopNativeGaugeExpand432 step n) ℝ)
    (B:∀n:ℕ,Matrix (RawTopNativeGaugeExpand432 step n) (RawTopNativeJointExpand432 step n) ℝ)
    (ρ KA KB:ℝ)(hρ:0<ρ)(hKA:0≤KA)(hKB:0≤KB)
    (hCaps:∀ᶠ n:ℕ in atTop,let N:=rawTopNativeExpandFine432 step n;let M:=rawTopNativeExpandCoarse432 n
      letI:NeZero N.val:=⟨N.ne_zero⟩
      letI:NeZero M.val:=⟨M.ne_zero⟩
      letI:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
      rawTopNativeRectCap432 (rawTopNativeFineGaugeAnchor432 N M step.L) (rawTopNativeFineGaugeAnchor432 N M step.L) ρ (A n) KA∧
      rawTopNativeRectCap432 (rawTopNativeFineGaugeAnchor432 N M step.L)
        (rawTopNativeJointAnchor432 (N:=N) (M:=M) step.L) ρ (B n) KB)
    (hA:∀x y r s c d,CauchySeq (rawTopNativeGaugeExpandEntry432 step A x y r s c d))
    (hB:∀x y r s c d,CauchySeq (rawTopNativeGaugeJointExpandEntry432 step B x y r s c d))
    (x y:LiftVector)(r:MidResidue step.L)(s:RawTopBlochSlot432 step.L)(c d:Fin 3)(R:ℕ)
    (hx:∀i,|x i|≤(R:ℤ))(hy:∀i,|y i|≤(R:ℤ)):
    CauchySeq (rawTopNativeGaugeJointExpandEntry432 step (fun n=>A n*B n) x y r s c d):=by
  classical
  let L:=step.L
  have hTail:Tendsto (fun P:ℕ=>2*KA*KB*Real.exp (-ρ*((P:ℝ)-(R:ℝ)))) atTop (𝓝 0):=by
    have he:Tendsto (fun P:ℕ=>-ρ*((P:ℝ)-(R:ℝ))) atTop atBot:=by
      have hP:Tendsto (fun P:ℕ=>(P:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
      have h:Tendsto (fun P:ℕ=>(P:ℝ)-(R:ℝ)) atTop atTop:=by
        simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-(R:ℝ)) hP
      exact Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hρ) h
    simpa using (Real.tendsto_exp_atBot.comp he).const_mul (2*KA*KB)
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hsmall:∀ᶠ P:ℕ in atTop,2*KA*KB*Real.exp (-ρ*((P:ℝ)-(R:ℝ)))<ε/2:=
    (tendsto_order.mp hTail).2 _ (by positivity)
  obtain ⟨P,hP⟩:=eventually_atTop.mp (hsmall.and (eventually_ge_atTop R))
  have hrP:R≤P:=(hP P le_rfl).2
  have htP:2*KA*KB*Real.exp (-ρ*((P:ℝ)-(R:ℝ)))<ε/2:=(hP P le_rfl).1
  let δ:=ε/(4*(1+KA+KB))
  have hδ:0<δ:=by unfold δ;positivity
  let H:=RawTopNativeGaugePhysicalWindow432 L P
  let z:=fun w:H=>rawTopNativeLiftWindowCoord432 P w.1
  have hz(w:H):∀i,|z w i|≤(P:ℤ):=rawTopNativeLiftWindowCoordBound432 P w.1

  have hL(w:H):∃a:ℕ,∀u≥a,∀v≥a,
      dist (rawTopNativeGaugeExpandEntry432 step A x (z w) r w.2.1 c w.2.2 u)
        (rawTopNativeGaugeExpandEntry432 step A x (z w) r w.2.1 c w.2.2 v)<δ:=
    (Metric.cauchySeq_iff.mp (hA x (z w) r w.2.1 c w.2.2)) δ hδ
  have hR(w:H):∃a:ℕ,∀u≥a,∀v≥a,
      dist (rawTopNativeGaugeJointExpandEntry432 step B (z w) y w.2.1 s w.2.2 d u)
        (rawTopNativeGaugeJointExpandEntry432 step B (z w) y w.2.1 s w.2.2 d v)<δ:=
    (Metric.cauchySeq_iff.mp (hB (z w) y w.2.1 s w.2.2 d)) δ hδ
  choose a ha using hL
  choose b hb using hR
  obtain ⟨T0,hCap⟩:=eventually_atTop.mp hCaps
  let T:=T0+2*P+1+∑w:H,a w+∑w:H,b w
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
  have hCu:=hCap u (by unfold T at hu;omega)
  have hCv:=hCap v (by unfold T at hv;omega)
  have hn:2*P<M.val:=by change 2*P<u+1;dsimp [T] at hu;omega
  have hm:2*P<M'.val:=by change 2*P<v+1;dsimp [T] at hv;omega

  let qx:H:=(rawTopNativeLiftWindowPoint432 P x (fun j=>(hx j).trans (by exact_mod_cast hrP)),r,c)
  let yN:=rawTopNativeJointExpandSlot432 step u y s d
  let yN':=rawTopNativeJointExpandSlot432 step v y s d
  have hX:=rawTopNativeGaugePhysicalFixedPoint432 (N:=N) (M:=M) (step:=step) (hNM:=rfl) P R hn hrP x hx r c
  have hX':=rawTopNativeGaugePhysicalFixedPoint432 (N:=N') (M:=M') (step:=step) (hNM:=rfl) P R hm hrP x hx r c
  have hY':=rawTopNativeJointPhysicalFixedPoint432 (N:=N') (M:=M') (step:=step) (hNM:=rfl) P R hm hrP y hy s d
  let e:=rawTopNativeGaugePhysicalWindowEmbed432 (N:=N) (M:=M) (step:=step) (hNM:=rfl) P hn
  let f:=rawTopNativeGaugePhysicalWindowEmbed432 (N:=N') (M:=M') (step:=step) (hNM:=rfl) P hm
  have he(w:H):e w=rawTopNativeGaugeExpandSlot432 step u (z w) w.2.1 w.2.2:=by
    unfold e rawTopNativeGaugePhysicalWindowEmbed432 rawTopNativeGaugeExpandSlot432
    simp only [Function.Embedding.coeFn_mk,rawTopNativeLiftWindowEmbed432,rawTopNativeLiftedNativeCoord432,z,Prod.eta]
  have hf(w:H):f w=rawTopNativeGaugeExpandSlot432 step v (z w) w.2.1 w.2.2:=by
    unfold f rawTopNativeGaugePhysicalWindowEmbed432 rawTopNativeGaugeExpandSlot432
    simp only [Function.Embedding.coeFn_mk,rawTopNativeLiftWindowEmbed432,rawTopNativeLiftedNativeCoord432,z,Prod.eta]
  have hex:e qx=rawTopNativeGaugeExpandSlot432 step u x r c:=by exact hX.1
  have hfx:f qx=rawTopNativeGaugeExpandSlot432 step v x r c:=by exact hX'.1
  have hLocalX(w:H):|A u (e qx) (e w)-A v (f qx) (f w)|≤δ:=by
    rw [hex,hfx,he w,hf w]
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
  have hyAnchor:dist (0:NativeSite M'.val) (rawTopNativeJointAnchor432 (N:=N') (M:=M') step.L yN')≤R:=by
    have hh:=hY'.2
    rw [hY'.1] at hh
    exact hh
  have hh:=rawTopNativeGaugeJointCrossWindowProduct432 (hNM:=rfl) (hNM':=rfl) P hn hm (A u) (B u) (A v) (B v)
    ρ KA KB R δ δ hρ.le hδ.le hδ.le hCu.1 hCu.2 hCv.1 hCv.2
    qx yN yN' hX.2 hyAnchor hLocalX hLocalY
  change |(A u*B u) (e qx) yN-(A v*B v) (f qx) yN'|≤_ at hh
  rw [hex,hfx] at hh
  rw [Real.dist_eq]
  change |(A u*B u) (rawTopNativeGaugeExpandSlot432 step u x r c) yN-
    (A v*B v) (rawTopNativeGaugeExpandSlot432 step v x r c) yN'|<ε
  refine hh.trans_lt ?_
  have hδprice:(KA+KB)*δ<ε/2:=by
    calc
      _≤(1+KA+KB)*δ:=mul_le_mul_of_nonneg_right (by linarith) hδ.le
      _=ε/4:=by unfold δ;field_simp [show (1+KA+KB:ℝ)≠0 by positivity] <;> ring
      _<ε/2:=by linarith
  nlinarith
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeGaugeJointProductEventuallyCauchy432
