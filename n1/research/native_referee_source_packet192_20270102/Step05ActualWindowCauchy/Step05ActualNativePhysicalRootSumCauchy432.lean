import Step05ActualNativeDirectCellWindow432
import Step05ActualNativeFiniteWindowSum432
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators Topology
open Filter
local notation "MC" n=>n+1
local instance directRootM(n:ℕ):NeZero (MC n):=⟨Nat.succ_ne_zero n⟩
local instance directRootMetric(n:ℕ):PseudoMetricSpace (NativeSite (MC n)):=nativeCoarseMetric (MC n)
variable {R:ℕ→Type}[∀n,Fintype (R n)][∀n,DecidableEq (R n)] {C:Type}[Fintype C]
set_option maxHeartbeats 2000000

/-- The exact original periodic sup metric and full native cell roster
suffice for a complete root aggregate limit. The exterior error is
paid by the fixed-anchor exponential mass, not the number of roots. -/
theorem rawTopNativePhysicalRootSumCauchy432
    (E:∀n:ℕ,R n≃NativeSite (MC n)×C)(a:∀n:ℕ,NativeSite (MC n))
    (F:∀n:ℕ,R n→ℝ)(ρ B:ℝ)(hρ:0<ρ)(hB:0≤B)(R0:ℕ)
    (hMass:∀ᶠ n:ℕ in atTop,dist (0:NativeSite (MC n)) (a n)≤R0 ∧
      (∑r:R n,Real.exp (ρ*dist (a n) (E n r).1)*|F n r|)≤B)
    (hF:∀x:Fin 4→ℤ,∀c:C,CauchySeq
      (fun n:ℕ=>F n ((E n).symm (fun j=>(x j:ZMod (MC n)),c)))):
    CauchySeq (fun n:ℕ=>∑r:R n,F n r):=by
  classical
  have hTail:Tendsto (fun P:ℕ=>2*B*Real.exp (-ρ*((P:ℝ)-(R0:ℝ)))) atTop (𝓝 0):=by
    have hP:Tendsto (fun P:ℕ=>(P:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
    have hh:Tendsto (fun P:ℕ=>(P:ℝ)-(R0:ℝ)) atTop atTop:=by
      simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-(R0:ℝ)) hP
    have h:Tendsto (fun P:ℕ=>-ρ*((P:ℝ)-(R0:ℝ))) atTop atBot:=Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hρ) hh
    simpa using (Real.tendsto_exp_atBot.comp h).const_mul (2*B)
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hsmall:∀ᶠ P:ℕ in atTop,2*B*Real.exp (-ρ*((P:ℝ)-(R0:ℝ)))<ε/2:=
    (tendsto_order.mp hTail).2 _ (by positivity)
  obtain ⟨P,hP⟩:=eventually_atTop.mp (hsmall.and (eventually_ge_atTop R0))
  have htP:2*B*Real.exp (-ρ*((P:ℝ)-(R0:ℝ)))<ε/2:=(hP P le_rfl).1
  let W:=RawTopNativeDirectWindow432 P×C
  let δ:=ε/(4*(1+(Fintype.card W:ℝ)))
  have hδ:0<δ:=by unfold δ;positivity
  let S:=fun w:W=>fun n:ℕ=>F n ((E n).symm
    (fun j=>(rawTopNativeDirectWindowCoord432 P w.1 j:ZMod (MC n)),w.2))
  have hS(w:W):CauchySeq (S w):=hF _ _
  have hg(w:W):∃t:ℕ,∀u≥t,∀v≥t,dist (S w u) (S w v)<δ:=Metric.cauchySeq_iff.mp (hS w) δ hδ
  choose t ht using hg
  obtain ⟨T0,hCap⟩:=eventually_atTop.mp hMass
  let T1:=T0+2*P+∑w:W,t w
  refine ⟨T1,?_⟩
  intro n hn m hm
  have hPn:2*P<MC n:=by unfold T1 at hn;omega
  have hPm:2*P<MC m:=by unfold T1 at hm;omega
  let e:=rawTopNativeDirectCellWindow432 (E n) P hPn
  let f:=rawTopNativeDirectCellWindow432 (E m) P hPm
  have hCn:=hCap n (by unfold T1 at hn;omega)
  have hCm:=hCap m (by unfold T1 at hm;omega)
  let Vn:Finset (R n):=Finset.univ\(Finset.univ.image e)
  let Vm:Finset (R m):=Finset.univ\(Finset.univ.image f)
  have hExterior(u:ℕ)(hu:2*P<MC u)
      (hCu:dist (0:NativeSite (MC u)) (a u)≤R0 ∧
        (∑r:R u,Real.exp (ρ*dist (a u) (E u r).1)*|F u r|)≤B):
      |∑r∈(Finset.univ:Finset (R u))\(Finset.univ.image (rawTopNativeDirectCellWindow432 (E u) P hu)),F u r|
      ≤B*Real.exp (-ρ*((P:ℝ)-(R0:ℝ))):=by
    let eu:=rawTopNativeDirectCellWindow432 (E u) P hu
    let U:Finset (R u):=Finset.univ\(Finset.univ.image eu)
    change |∑r∈U,F u r|≤_
    calc
      _≤∑r∈U,|F u r|:=Finset.abs_sum_le_sum_abs _ _
      _≤∑r∈U,(Real.exp (ρ*dist (a u) (E u r).1)*|F u r|)*Real.exp (-ρ*((P:ℝ)-(R0:ℝ))):=by
        apply Finset.sum_le_sum
        intro r hr
        have ho:∀w:W,eu w≠r:=by
          intro w he
          exact (Finset.mem_sdiff.mp hr).2 (Finset.mem_image.mpr ⟨w,Finset.mem_univ _,he⟩)
        have hf:=rawTopNativeDirectCellWindowOutsideFar432 (E u) P hu r ho
        have hd:(P:ℝ)-(R0:ℝ)≤dist (a u) (E u r).1:=by
          linarith [dist_triangle (0:NativeSite (MC u)) (a u) (E u r).1,hCu.1]
        rw [show Real.exp (ρ*dist (a u) (E u r).1)*|F u r| * Real.exp (-ρ*((P:ℝ)-(R0:ℝ)))=
          Real.exp (ρ*dist (a u) (E u r).1 + (-ρ*((P:ℝ)-(R0:ℝ))))*|F u r| by rw [Real.exp_add];ring]
        exact le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp (by linarith [mul_le_mul_of_nonneg_left hd hρ.le]))
      _≤_:=by
        rw [←Finset.sum_mul]
        apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
        exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun r _ _=>by positivity)).trans hCu.2
  have hN:=hExterior n hPn hCn
  have hM:=hExterior m hPm hCm
  have hErr(w:W):|F n (e w)-F m (f w)|≤δ:=by
    have hle:t w≤T1:=by
      have h:=Finset.single_le_sum (f:=t) (fun _ _=>Nat.zero_le _) (Finset.mem_univ w)
      unfold T1;omega
    exact (ht w n (hle.trans hn) m (hle.trans hm)).le
  have hSum:|(∑w:W,F n (e w))-(∑w:W,F m (f w))|≤(Fintype.card W:ℝ)*δ:=by
    rw [←Finset.sum_sub_distrib]
    calc
      _≤∑w:W,|F n (e w)-F m (f w)|:=Finset.abs_sum_le_sum_abs _ _
      _≤∑_w:W,δ:=Finset.sum_le_sum (fun w _=>hErr w)
      _=_:=by rw [Finset.sum_const,nsmul_eq_mul];simp
  rw [Real.dist_eq,rawTopNativeFiniteWindowSplit432 e (F n),rawTopNativeFiniteWindowSplit432 f (F m)]
  have ht:|(∑w:W,F n (e w))+(∑r∈Vn,F n r)-
      ((∑w:W,F m (f w))+(∑r∈Vm,F m r))|≤
      (Fintype.card W:ℝ)*δ+2*B*Real.exp (-ρ*((P:ℝ)-(R0:ℝ))):=by
    change |∑r∈Vn,F n r|≤_ at hN
    change |∑r∈Vm,F m r|≤_ at hM
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hSum).1,(abs_le.mp hN).1,(abs_le.mp hM).2],
      by linarith [(abs_le.mp hSum).2,(abs_le.mp hN).2,(abs_le.mp hM).1]⟩
  refine ht.trans_lt ?_
  have hd:(Fintype.card W:ℝ)*δ<ε/2:=by
    calc
      _≤(1+(Fintype.card W:ℝ))*δ:=mul_le_mul_of_nonneg_right (by linarith) hδ.le
      _=ε/4:=by unfold δ;field_simp [show (1+(Fintype.card W:ℝ):ℝ)≠0 by positivity] <;> ring
      _<ε/2:=by linarith
  linarith
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativePhysicalRootSumCauchy432
