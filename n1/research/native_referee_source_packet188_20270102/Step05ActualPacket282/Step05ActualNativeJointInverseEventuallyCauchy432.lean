import Step05ActualNativeJointKernelFamily432

/-! True finite original joint inverse has a Cauchy entry in the same
expanding physical cell labels under genuine inverse/precision
weighted caps and pointwise local precision convergence. No fitted
inverse is supplied independently of the same finite inverse. -/
set_option maxHeartbeats 2000000
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualGeneratedSeedGeometry851
open scoped Matrix BigOperators Topology
open Filter
theorem rawTopNativeJointInverseEventuallyCauchy432(step:ActualOrdinaryHistoryStep)
    (A U:∀n:ℕ,Matrix (RawTopNativeJointExpand432 step n) (RawTopNativeJointExpand432 step n) ℝ)
    (ρ σ K KQ:ℝ)(hρ:0<ρ)(hσ:0≤σ)(hK:0≤K)(hKQ:0≤KQ)
    (hCaps:∀ᶠ n:ℕ in atTop,let N:=rawTopNativeExpandFine432 step n;let M:=rawTopNativeExpandCoarse432 n
      letI:NeZero N.val:=⟨N.ne_zero⟩
      letI:NeZero M.val:=⟨M.ne_zero⟩
      letI:DecidableEq (RawTopNativeJointExpand432 step n):=Classical.decEq _
      letI:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
      U n*A n=1 ∧ A n*U n=1 ∧
      rawTopNativeRectCap432 (rawTopNativeJointAnchor432 (N:=N) (M:=M) step.L)
        (rawTopNativeJointAnchor432 (N:=N) (M:=M) step.L) ρ (U n) K∧
      rawTopNativeRectCap432 (rawTopNativeJointAnchor432 (N:=N) (M:=M) step.L)
        (rawTopNativeJointAnchor432 (N:=N) (M:=M) step.L) σ (A n) KQ)
    (hA:∀x y r s c d,CauchySeq (rawTopNativeJointExpandEntry432 step A x y r s c d))
    (x y:LiftVector)(r s:RawTopBlochSlot432 step.L)(c d:Fin 3)(R:ℕ)
    (hx:∀i,|x i|≤(R:ℤ))(hy:∀i,|y i|≤(R:ℤ)):
    CauchySeq (rawTopNativeJointExpandEntry432 step U x y r s c d):=by
  classical
  have hTail:Tendsto (fun P:ℕ=>K*KQ*(2*(K*Real.exp (-ρ*((P:ℝ)-(R:ℝ)))))) atTop (𝓝 0):=by
    have he:Tendsto (fun P:ℕ=>-ρ*((P:ℝ)-(R:ℝ))) atTop atBot:=by
      have hP:Tendsto (fun P:ℕ=>(P:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
      have h:Tendsto (fun P:ℕ=>(P:ℝ)-(R:ℝ)) atTop atTop:=by
        simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-(R:ℝ)) hP
      exact Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hρ) h
    have h: (fun P:ℕ=>K*KQ*(2*(K*Real.exp (-ρ*((P:ℝ)-(R:ℝ))))))=
      (fun P:ℕ=> (K*KQ*2*K)*Real.exp (-ρ*((P:ℝ)-(R:ℝ)))):=by funext P;ring
    rw [h]
    simpa using (Real.tendsto_exp_atBot.comp he).const_mul (K*KQ*2*K)
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hsmall:∀ᶠ P:ℕ in atTop,K*KQ*(2*(K*Real.exp (-ρ*((P:ℝ)-(R:ℝ)))))<ε/2:=
    (tendsto_order.mp hTail).2 _ (by positivity)
  obtain ⟨P,hP⟩:=eventually_atTop.mp (hsmall.and (eventually_ge_atTop R))
  have hrP:R≤P:=(hP P le_rfl).2
  have htP:K*KQ*(2*(K*Real.exp (-ρ*((P:ℝ)-(R:ℝ)))))<ε/2:=(hP P le_rfl).1
  let δ:=ε/(4*(1+K*K))
  have hδ:0<δ:=by unfold δ;positivity
  let H:=RawTopNativeJointPhysicalWindow432 step.L P
  let z:=fun w:H=>rawTopNativeLiftWindowCoord432 P w.1
  have hLocal(i j:H):∃a:ℕ,∀u≥a,∀v≥a,
      dist (rawTopNativeJointExpandEntry432 step A (z i) (z j) i.2.1 j.2.1 i.2.2 j.2.2 u)
        (rawTopNativeJointExpandEntry432 step A (z i) (z j) i.2.1 j.2.1 i.2.2 j.2.2 v)<δ:=
    (Metric.cauchySeq_iff.mp (hA (z i) (z j) i.2.1 j.2.1 i.2.2 j.2.2)) δ hδ
  choose a ha using hLocal
  obtain ⟨T0,hCap⟩:=eventually_atTop.mp hCaps
  let T:=2*P+1+T0+∑i:H,∑j:H,a i j
  refine ⟨T,?_⟩
  intro u hu v hv
  let N:=rawTopNativeExpandFine432 step u
  let M:=rawTopNativeExpandCoarse432 u
  let N':=rawTopNativeExpandFine432 step v
  let M':=rawTopNativeExpandCoarse432 v
  letI:NeZero N.val:=⟨N.ne_zero⟩
  letI:NeZero M.val:=⟨M.ne_zero⟩
  letI:NeZero N'.val:=⟨N'.ne_zero⟩
  letI:NeZero M'.val:=⟨M'.ne_zero⟩
  letI:DecidableEq (RawTopNativeJointExpand432 step u):=Classical.decEq _
  letI:DecidableEq (RawTopNativeJointExpand432 step v):=Classical.decEq _
  letI:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
  letI:PseudoMetricSpace (NativeSite M'.val):=nativeCoarseMetric M'.val
  have hn:2*P<M.val:=by change 2*P<u+1;dsimp [T] at hu;omega
  have hm:2*P<M'.val:=by change 2*P<v+1;dsimp [T] at hv;omega
  let qx:H:=(rawTopNativeLiftWindowPoint432 P x (fun j=>(hx j).trans (by exact_mod_cast hrP)),r,c)
  let qy:H:=(rawTopNativeLiftWindowPoint432 P y (fun j=>(hy j).trans (by exact_mod_cast hrP)),s,d)
  have hX:=rawTopNativeJointPhysicalFixedPoint432 (N:=N) (M:=M) (step:=step) (hNM:=rfl) P R hn hrP x hx r c
  have hY:=rawTopNativeJointPhysicalFixedPoint432 (N:=N) (M:=M) (step:=step) (hNM:=rfl) P R hn hrP y hy s d
  have hX':=rawTopNativeJointPhysicalFixedPoint432 (N:=N') (M:=M') (step:=step) (hNM:=rfl) P R hm hrP x hx r c
  have hY':=rawTopNativeJointPhysicalFixedPoint432 (N:=N') (M:=M') (step:=step) (hNM:=rfl) P R hm hrP y hy s d
  let e:=rawTopNativeJointPhysicalWindowEmbed432 (N:=N) (M:=M) (step:=step) (hNM:=rfl) P hn
  let f:=rawTopNativeJointPhysicalWindowEmbed432 (N:=N') (M:=M') (step:=step) (hNM:=rfl) P hm
  have he(w:H):e w=rawTopNativeJointExpandSlot432 step u (z w) w.2.1 w.2.2:=by
    unfold e rawTopNativeJointPhysicalWindowEmbed432 rawTopNativeJointExpandSlot432
    simp only [Function.Embedding.coeFn_mk,rawTopNativeLiftWindowEmbed432,rawTopNativeLiftedNativeCoord432,z,Prod.eta]
  have hf(w:H):f w=rawTopNativeJointExpandSlot432 step v (z w) w.2.1 w.2.2:=by
    unfold f rawTopNativeJointPhysicalWindowEmbed432 rawTopNativeJointExpandSlot432
    simp only [Function.Embedding.coeFn_mk,rawTopNativeLiftWindowEmbed432,rawTopNativeLiftedNativeCoord432,z,Prod.eta]
  have hD(i j:H):|A v (f i) (f j)-A u (e i) (e j)|≤δ:=by
    rw [he,he,hf,hf]
    have haj:a i j≤T:=by
      have h1:=Finset.single_le_sum (f:=a i) (fun _ _=>Nat.zero_le _) (Finset.mem_univ j)
      have h2:=Finset.single_le_sum (f:=fun i:H=>∑j:H,a i j) (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
      unfold T;omega
    exact (ha i j v (haj.trans hv) u (haj.trans hu)).le
  have hCu:=hCap u (by unfold T at hu;omega)
  have hCv:=hCap v (by unfold T at hv;omega)
  have hh:=rawTopNativeActualJointCrossWindowInversePrice432 (hNM:=rfl) (hNM':=rfl) P hn hm (A u) (U u) (A v) (U v)
    hCu.1 hCv.2.1 ρ σ K KQ R δ hρ.le hσ hδ.le
    hCu.2.2.1 hCv.2.2.1 hCu.2.2.2 hCv.2.2.2 qx qy hX.2 hY'.2 hD
  rw [hX.1,hY.1,hX'.1,hY'.1] at hh
  rw [Real.dist_eq]
  refine hh.trans_lt ?_
  have hδprice:K*K*δ<ε/2:=by
    calc
      _≤(1+K*K)*δ:=mul_le_mul_of_nonneg_right (by linarith) hδ.le
      _=ε/4:=by unfold δ;field_simp [show (1+K*K:ℝ)≠0 by positivity] <;> ring
      _<ε/2:=by linarith
  linarith
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeJointInverseEventuallyCauchy432
