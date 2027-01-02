import Step05ActualNativeT0PhysicalCellLimit432
import Step05ActualNativeT0PowerWeighted432
import Step05ActualNativeT0PowerWindowPrice432

/-! Actual original finite powers of T0 have genuine expanding
physical centered-cell limits. The local product comparison uses the
true finite common gauge window and actual weighted exterior estimates;
no product of unregistered synthetic limit kernels is inserted. -/
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualResolventExponential851 XuGap.ActualNativeInverseShell851
open scoped Matrix BigOperators Topology
open Filter

def rawTopNativeT0PowerPhysicalCellSequence432(step:ActualOrdinaryHistoryStep)(k:ℕ)
    (x y:LiftVector)(r s:MidResidue step.L)(c d:Fin 3)(m:ℕ):ℝ:=by
  let M:ℕ+:=⟨m+1,Nat.succ_pos m⟩
  let N:ℕ+:=⟨step.L*(m+1),Nat.mul_pos step.hL (Nat.succ_pos m)⟩
  letI:NeZero M.val:=⟨M.ne_zero⟩
  letI:NeZero N.val:=⟨N.ne_zero⟩
  letI:DecidableEq (RawTopOriginalGaugeSite432 N):=Classical.decEq _
  let E:=rawTopNativeGaugeCellEquiv432 (N:=N) (M:=M) (step:=step) (hNM:=rfl)
  exact ((rawTopOriginalT0432 N step)^k) (E.symm ((fun i=>(x i:ZMod M.val)),r,c))
    (E.symm ((fun i=>(y i:ZMod M.val)),s,d))

theorem rawTopNativeT0PowerOnePhysicalEq432(step:ActualOrdinaryHistoryStep)
    (x y:LiftVector)(r s:MidResidue step.L)(c d:Fin 3):
    rawTopNativeT0PowerPhysicalCellSequence432 step 1 x y r s c d=
      rawTopNativeT0PhysicalCellSequence432 step x y r s c d:=by
  funext m
  let M:ℕ+:=⟨m+1,Nat.succ_pos m⟩
  let N:ℕ+:=⟨step.L*(m+1),Nat.mul_pos step.hL (Nat.succ_pos m)⟩
  letI:NeZero M.val:=⟨M.ne_zero⟩
  letI:NeZero N.val:=⟨N.ne_zero⟩
  letI:DecidableEq (RawTopOriginalGaugeSite432 N):=Classical.decEq _
  let E:=rawTopNativeGaugeCellEquiv432 (N:=N) (M:=M) (step:=step) (hNM:=rfl)
  let q:=E.symm ((fun i=>(x i:ZMod M.val)),r,c)
  let p:=E.symm ((fun i=>(y i:ZMod M.val)),s,d)
  change ((rawTopOriginalT0432 N step)^1) q p=rawTopOriginalT0432 N step q p
  exact congrArg (fun A:Matrix (RawTopOriginalGaugeSite432 N) (RawTopOriginalGaugeSite432 N) ℝ=>A q p)
    (pow_one (rawTopOriginalT0432 N step))

theorem rawTopNativeT0PowerPhysicalCellCauchy432(step:ActualOrdinaryHistoryStep)(k:ℕ):
    ∀(x y:LiftVector)(r s:MidResidue step.L)(c d:Fin 3)(R:ℕ),
      (∀i,|x i|≤(R:ℤ))→(∀i,|y i|≤(R:ℤ))→
      CauchySeq (rawTopNativeT0PowerPhysicalCellSequence432 step (k+1) x y r s c d):=by
  classical
  induction k with
  | zero=>
    intro x y r s c d R hx hy
    obtain ⟨a,ha⟩:=rawTopNativeT0PhysicalCellLimit432 step x y r s c d R hx hy
    apply Tendsto.cauchySeq (x:=a)
    simpa only [Nat.zero_add,rawTopNativeT0PowerOnePhysicalEq432] using ha
  | succ k ih=>
    intro x y r s c d R hx hy
    let L:=step.L
    let γ:=rawTopNativeT0PhysicalSplitRate432 step
    let K0:=rawTopNativeT0PhysicalSplitCap432 step
    let KA:=K0^(k+1)
    let KB:=K0
    have hγ:0<γ:=by
      let M:ℕ+:=1
      let N:ℕ+:=⟨L,step.hL⟩
      exact (rawTopNativeT0PhysicalSplitWeighted432 (N:=N) (M:=M) step (by simp [N,M,L]) 1).1
    have hK:0≤K0:=by
      let M:ℕ+:=1
      let N:ℕ+:=⟨L,step.hL⟩
      have hh:0≤K0^1:=(rawTopNativeT0PhysicalSplitWeighted432 (N:=N) (M:=M) step (by simp [N,M,L]) 1).2.1
      simpa using hh
    have hKA:0≤KA:=pow_nonneg hK _
    have hTail:Tendsto (fun P:ℕ=>2*KA*KB*Real.exp (-(γ/2)*((P:ℝ)-(R:ℝ)))) atTop (𝓝 0):=by
      have he:Tendsto (fun P:ℕ=>-(γ/2)*((P:ℝ)-(R:ℝ))) atTop atBot:=by
        have hP:Tendsto (fun P:ℕ=>(P:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
        have h:Tendsto (fun P:ℕ=>(P:ℝ)-(R:ℝ)) atTop atTop:=by
          simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-(R:ℝ)) hP
        exact Filter.Tendsto.const_mul_atTop_of_neg (by linarith) h
      simpa using (Real.tendsto_exp_atBot.comp he).const_mul (2*KA*KB)
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hsmall:∀ᶠ P:ℕ in atTop,2*KA*KB*Real.exp (-(γ/2)*((P:ℝ)-(R:ℝ)))<ε/2:=
      (tendsto_order.mp hTail).2 _ (by positivity)
    obtain ⟨P,hP⟩:=eventually_atTop.mp (hsmall.and (eventually_ge_atTop R))
    have hrP:R≤P:=(hP P le_rfl).2
    have htP:2*KA*KB*Real.exp (-(γ/2)*((P:ℝ)-(R:ℝ)))<ε/2:=(hP P le_rfl).1
    let δ:=ε/(4*(1+KA+KB))
    have hδ:0<δ:=by unfold δ;positivity
    let H:=RawTopNativeGaugePhysicalWindow432 L P
    let z:=fun w:H=>rawTopNativeLiftWindowCoord432 P w.1
    have hz(w:H):∀i,|z w i|≤(P:ℤ):=rawTopNativeLiftWindowCoordBound432 P w.1
    have hL(w:H):∃a:ℕ,∀u≥a,∀v≥a,
        dist (rawTopNativeT0PowerPhysicalCellSequence432 step (k+1) x (z w) r w.2.1 c w.2.2 u)
          (rawTopNativeT0PowerPhysicalCellSequence432 step (k+1) x (z w) r w.2.1 c w.2.2 v)<δ:=
      (Metric.cauchySeq_iff.mp (ih x (z w) r w.2.1 c w.2.2 P
        (fun i=>(hx i).trans (by exact_mod_cast hrP)) (hz w))) δ hδ
    have hR(w:H):∃a:ℕ,∀u≥a,∀v≥a,
        dist (rawTopNativeT0PowerPhysicalCellSequence432 step 1 (z w) y w.2.1 s w.2.2 d u)
          (rawTopNativeT0PowerPhysicalCellSequence432 step 1 (z w) y w.2.1 s w.2.2 d v)<δ:=by
      obtain ⟨b,hb⟩:=rawTopNativeT0PhysicalCellLimit432 step (z w) y w.2.1 s w.2.2 d P
        (hz w) (fun i=>(hy i).trans (by exact_mod_cast hrP))
      have hh:CauchySeq (rawTopNativeT0PowerPhysicalCellSequence432 step 1 (z w) y w.2.1 s w.2.2 d):=by
        apply Tendsto.cauchySeq (x:=b)
        simpa only [rawTopNativeT0PowerOnePhysicalEq432] using hb
      exact (Metric.cauchySeq_iff.mp hh) δ hδ
    choose a ha using hL
    choose b hb using hR
    let T:=2*P+1+∑w:H,a w+∑w:H,b w
    refine ⟨T,?_⟩
    intro u hu v hv
    let M:ℕ+:=⟨u+1,Nat.succ_pos u⟩
    let N:ℕ+:=⟨L*(u+1),Nat.mul_pos step.hL (Nat.succ_pos u)⟩
    let M':ℕ+:=⟨v+1,Nat.succ_pos v⟩
    let N':ℕ+:=⟨L*(v+1),Nat.mul_pos step.hL (Nat.succ_pos v)⟩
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
    let qx:H:=(rawTopNativeLiftWindowPoint432 P x (fun j=>(hx j).trans (by exact_mod_cast hrP)),r,c)
    let qy:H:=(rawTopNativeLiftWindowPoint432 P y (fun j=>(hy j).trans (by exact_mod_cast hrP)),s,d)
    have hX:=rawTopNativeGaugePhysicalFixedPoint432 (N:=N) (M:=M) (step:=step) (hNM:=rfl) P R hn hrP x hx r c
    have hY:=rawTopNativeGaugePhysicalFixedPoint432 (N:=N) (M:=M) (step:=step) (hNM:=rfl) P R hn hrP y hy s d
    have hX':=rawTopNativeGaugePhysicalFixedPoint432 (N:=N') (M:=M') (step:=step) (hNM:=rfl) P R hm hrP x hx r c
    have hY':=rawTopNativeGaugePhysicalFixedPoint432 (N:=N') (M:=M') (step:=step) (hNM:=rfl) P R hm hrP y hy s d
    let e:=rawTopNativeGaugePhysicalWindowEmbed432 (N:=N) (M:=M) (step:=step) (hNM:=rfl) P hn
    let f:=rawTopNativeGaugePhysicalWindowEmbed432 (N:=N') (M:=M') (step:=step) (hNM:=rfl) P hm
    have he(w:H):e w=(rawTopNativeGaugeCellEquiv432 (N:=N) (M:=M) (step:=step) (hNM:=rfl)).symm
        ((fun j=>(z w j:ZMod M.val)),w.2):=by
      unfold e rawTopNativeGaugePhysicalWindowEmbed432
      simp only [Function.Embedding.coeFn_mk,rawTopNativeLiftWindowEmbed432,rawTopNativeLiftedNativeCoord432,z]
    have hf(w:H):f w=(rawTopNativeGaugeCellEquiv432 (N:=N') (M:=M') (step:=step) (hNM:=rfl)).symm
        ((fun j=>(z w j:ZMod M'.val)),w.2):=by
      unfold f rawTopNativeGaugePhysicalWindowEmbed432
      simp only [Function.Embedding.coeFn_mk,rawTopNativeLiftWindowEmbed432,rawTopNativeLiftedNativeCoord432,z]
    have hLocalX(w:H):|((rawTopOriginalT0432 N step)^(k+1)) (e qx) (e w)-
      ((rawTopOriginalT0432 N' step)^(k+1)) (f qx) (f w)|≤δ:=by
      rw [hX.1,hX'.1,he w,hf w]
      have haw:a w≤T:=by
        have h:=Finset.single_le_sum (f:=a) (fun _ _=>Nat.zero_le _) (Finset.mem_univ w)
        unfold T
        omega
      exact (ha w u (haw.trans hu) v (haw.trans hv)).le
    have hLocalY(w:H):|rawTopOriginalT0432 N step (e w) (e qy)-
      rawTopOriginalT0432 N' step (f w) (f qy)|≤δ:=by
      rw [hY.1,hY'.1,he w,hf w]
      have hbw:b w≤T:=by
        have h:=Finset.single_le_sum (f:=b) (fun _ _=>Nat.zero_le _) (Finset.mem_univ w)
        unfold T
        omega
      have hh:=(hb w u (hbw.trans hu) v (hbw.trans hv)).le
      simpa only [rawTopNativeT0PowerPhysicalCellSequence432,Real.dist_eq,pow_one,N,N',M,M',L] using hh
    have hh:=rawTopNativeT0PowerWindowPrice432 (hNM:=rfl) (hNM':=rfl) P hn hm (k+1)
      R δ hδ.le qx qy hX.2 hY'.2 hLocalX hLocalY
    rw [hX.1,hY.1,hX'.1,hY'.1] at hh
    rw [Real.dist_eq]
    change |((rawTopOriginalT0432 N step)^(k+1+1))
      ((rawTopNativeGaugeCellEquiv432 (N:=N) (M:=M) (step:=step) (hNM:=rfl)).symm ((fun j=>(x j:ZMod M.val)),r,c))
      ((rawTopNativeGaugeCellEquiv432 (N:=N) (M:=M) (step:=step) (hNM:=rfl)).symm ((fun j=>(y j:ZMod M.val)),s,d))-
      ((rawTopOriginalT0432 N' step)^(k+1+1))
      ((rawTopNativeGaugeCellEquiv432 (N:=N') (M:=M') (step:=step) (hNM:=rfl)).symm ((fun j=>(x j:ZMod M'.val)),r,c))
      ((rawTopNativeGaugeCellEquiv432 (N:=N') (M:=M') (step:=step) (hNM:=rfl)).symm ((fun j=>(y j:ZMod M'.val)),s,d))|<ε
    refine hh.trans_lt ?_
    have hδprice:(KA+KB)*δ<ε/2:=by
      calc
        _≤(1+KA+KB)*δ:=mul_le_mul_of_nonneg_right (by linarith) hδ.le
        _=ε/4:=by
          unfold δ
          field_simp [show (1+KA+KB:ℝ)≠0 by positivity]
          <;> ring
        _<ε/2:=by linarith
    nlinarith
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeT0PowerPhysicalCellCauchy432

#print axioms Step17Source.Occupied.Marked.rawTopNativeT0PowerOnePhysicalEq432
