import Step05ActualNativeG0PhysicalCrossWindow432
import Step05ActualNativeGaugePhysicalFixedPoint432
import Mathlib.Topology.MetricSpace.Cauchy

/-! Actual same centered gauge cells at periods N=L(m+1). The
comparison uses arbitrary common lifted windows and then lets
their true exterior error tend to zero, no chosen limiting inverse
input. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualGeneratedSeedGeometry851
open XuGap.ActualResolventExponential851 XuGap.ActualNativeInverseShell851
open scoped Matrix BigOperators Topology
open Filter

def rawTopNativeG0PhysicalCellSequence432(step:ActualOrdinaryHistoryStep)
    (x y:LiftVector)(r s:MidResidue step.L)(c d:Fin 3)(m:ℕ):ℝ:=by
  let M:ℕ+:=⟨m+1,Nat.succ_pos m⟩
  let N:ℕ+:=⟨step.L*(m+1),Nat.mul_pos step.hL (Nat.succ_pos m)⟩
  letI:NeZero M.val:=⟨M.ne_zero⟩
  letI:NeZero N.val:=⟨N.ne_zero⟩
  let E:=rawTopNativeGaugeCellEquiv432 (N:=N) (M:=M) (step:=step) (hNM:=rfl)
  exact ((rawTopOriginalG0432 N step)⁻¹) (E.symm ((fun i=>(x i:ZMod M.val)),r,c))
    (E.symm ((fun i=>(y i:ZMod M.val)),s,d))

theorem rawTopNativeG0PhysicalCellCauchy432(step:ActualOrdinaryHistoryStep)
    (x y:LiftVector)(r s:MidResidue step.L)(c d:Fin 3)
    (R:ℕ)(hx:∀i,|x i|≤(R:ℤ))(hy:∀i,|y i|≤(R:ℤ)):
    CauchySeq (rawTopNativeG0PhysicalCellSequence432 step x y r s c d):=by
  classical
  let L:=step.L
  let B:=144*(Real.exp 1)^2+((L:ℝ)⁻¹)^2
  let m0:=((L:ℝ)⁻¹)^2
  let W:=1+B/20
  let q:=(20-m0)/20
  let γ:=splitRate 1 W q
  let K:=((20:ℝ)⁻¹*splitConstant 1 W q)*3*(L:ℝ)^4*nativeShellConstant (γ/2)
  have hγ:0<γ:=by
    let M:ℕ+:=1
    let N:ℕ+:=⟨L,step.hL⟩
    exact (rawTopNativeG0InverseWeightedRowsCols432 N M step (by simp [N,M,L]) 1 (by norm_num)).1
  have hTail:Tendsto (fun P:ℕ=>2*K^2*B*Real.exp (-(γ/2)*((P:ℝ)-(R:ℝ)))) atTop (𝓝 0):=by
    have he:Tendsto (fun P:ℕ=>-(γ/2)*((P:ℝ)-(R:ℝ))) atTop atBot:=by
      have hP:Tendsto (fun P:ℕ=>(P:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
      have h:Tendsto (fun P:ℕ=>(P:ℝ)-(R:ℝ)) atTop atTop:=by
        simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-(R:ℝ)) hP
      exact Filter.Tendsto.const_mul_atTop_of_neg (by linarith) h
    have h:=Real.tendsto_exp_atBot.comp he
    simpa using h.const_mul (2*K^2*B)
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hsmall:∀ᶠ P:ℕ in atTop,2*K^2*B*Real.exp (-(γ/2)*((P:ℝ)-(R:ℝ)))<ε:=
    (tendsto_order.mp hTail).2 ε hε
  obtain ⟨P,hP⟩:=eventually_atTop.mp (hsmall.and (eventually_ge_atTop R))
  have hrP:R≤P:=(hP P le_rfl).2
  have htP:2*K^2*B*Real.exp (-(γ/2)*((P:ℝ)-(R:ℝ)))<ε:=(hP P le_rfl).1
  let T:=2*(L*P+L+1)+2*P+1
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
  letI:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
  letI:PseudoMetricSpace (NativeSite M'.val):=nativeCoarseMetric M'.val
  have hn:2*P<M.val:=by change 2*P<u+1;dsimp [T] at hu;omega
  have hm:2*P<M'.val:=by change 2*P<v+1;dsimp [T] at hv;omega
  have hN:2*(L*P+L+1)<N.val:=by
    have hL:1≤L:=step.hL
    change 2*(L*P+L+1)<L*(u+1)
    have hh:u+1≤L*(u+1):=by simpa using Nat.mul_le_mul_right (u+1) hL
    dsimp [T] at hu
    omega
  have hN':2*(L*P+L+1)<N'.val:=by
    have hL:1≤L:=step.hL
    change 2*(L*P+L+1)<L*(v+1)
    have hh:v+1≤L*(v+1):=by simpa using Nat.mul_le_mul_right (v+1) hL
    dsimp [T] at hv
    omega
  let qx:RawTopNativeGaugePhysicalWindow432 L P:=
    (rawTopNativeLiftWindowPoint432 P x (fun j=>(hx j).trans (by exact_mod_cast hrP)),r,c)
  let qy:RawTopNativeGaugePhysicalWindow432 L P:=
    (rawTopNativeLiftWindowPoint432 P y (fun j=>(hy j).trans (by exact_mod_cast hrP)),s,d)
  have hX:=rawTopNativeGaugePhysicalFixedPoint432 (N:=N) (M:=M) (step:=step) (hNM:=rfl) P R hn hrP x hx r c
  have hY:=rawTopNativeGaugePhysicalFixedPoint432 (N:=N) (M:=M) (step:=step) (hNM:=rfl) P R hn hrP y hy s d
  have hX':=rawTopNativeGaugePhysicalFixedPoint432 (N:=N') (M:=M') (step:=step) (hNM:=rfl) P R hm hrP x hx r c
  have hY':=rawTopNativeGaugePhysicalFixedPoint432 (N:=N') (M:=M') (step:=step) (hNM:=rfl) P R hm hrP y hy s d
  have hb:=rawTopNativeG0PhysicalCrossWindow432 (N:=N) (M:=M) (N':=N') (M':=M') (step:=step) (hNM:=rfl) (hNM':=rfl)
    P hn hm hN hN' 1 (by norm_num) R qx qy hX.2 hY'.2
  dsimp only at hb
  rw [hX.1,hY.1,hX'.1,hY'.1] at hb
  rw [Real.dist_eq]
  exact hb.2.2.trans_lt htP

theorem rawTopNativeG0PhysicalCellLimit432(step:ActualOrdinaryHistoryStep)
    (x y:LiftVector)(r s:MidResidue step.L)(c d:Fin 3)
    (R:ℕ)(hx:∀i,|x i|≤(R:ℤ))(hy:∀i,|y i|≤(R:ℤ)):
    ∃a:ℝ,Tendsto (rawTopNativeG0PhysicalCellSequence432 step x y r s c d) atTop (𝓝 a):=
  cauchySeq_tendsto_of_complete (rawTopNativeG0PhysicalCellCauchy432 step x y r s c d R hx hy)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeG0PhysicalCellLimit432
