import Step05ActualNativeTensorSubstitutionCrossWindow432
import Step05ActualNativeDirectCellWindow432
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap XuGap.ActualGeneratedSeedGeometry851
open scoped Matrix BigOperators Topology
open Filter
local notation "MC" n=>n+1
local instance subCellCauchyM(n:ℕ):NeZero (MC n):=⟨Nat.succ_ne_zero n⟩
local instance subCellCauchyMetric(n:ℕ):PseudoMetricSpace (NativeSite (MC n)):=nativeCoarseMetric (MC n)
set_option maxHeartbeats 2000000

theorem rawTopNativeFiniteProductCauchy432{S:Type}[Fintype S](f:S→ℕ→ℝ)(hf:∀s,CauchySeq (f s)):
    CauchySeq (fun n:ℕ=>∏s:S,f s n):=by
  choose v hv using fun s=>cauchySeq_tendsto_of_complete (hf s)
  exact (tendsto_finsetProd Finset.univ (fun s _=>hv s)).cauchySeq

variable {I J R:ℕ→Type}[∀n,Fintype (I n)][∀n,Fintype (J n)][∀n,DecidableEq (I n)]
variable {C:Type}[Fintype C]
def rawTopNativeLiftedCellRead432(E:∀n:ℕ,I n≃NativeSite (MC n)×C)(n:ℕ)(x:(Fin 4→ℤ))(c:C):I n:=
  (E n).symm (fun j=>(x j:ZMod (MC n)),c)

theorem rawTopNativePhysicalTensorSubstitutionCauchy432(k:ℕ)
    (E:∀n:ℕ,I n≃NativeSite (MC n)×C)(r0:∀n:ℕ,R n→NativeSite (MC n))
    (T:∀n:ℕ,R n→(Fin k→I n)→ℝ)(A:∀n:ℕ,Matrix (I n) (J n) ℝ)
    (r:∀n:ℕ,R n)(q:∀n:ℕ,Fin k→J n)(ρ H K:ℝ)(hρ:0<ρ)(hH:0≤H)(hK:0≤K)(R0:ℕ)
    (hRoot:∀ᶠ n:ℕ in atTop,dist (0:NativeSite (MC n)) (r0 n (r n))≤R0 ∧
      (∑v:Fin k→I n,rawTopNativeTensorRootWeight432 (r0 n) (fun i=>(E n i).1) ρ (T n) (r n) v)≤H)
    (hMatrix:∀ᶠ n:ℕ in atTop,∀i j,|A n i j|≤K)
    (hT:∀x:Fin k→(Fin 4→ℤ),∀c:Fin k→C,CauchySeq (fun n:ℕ=>T n (r n) (fun t=>rawTopNativeLiftedCellRead432 E n (x t) (c t))))
    (hA:∀x:(Fin 4→ℤ),∀c:C,∀t:Fin k,CauchySeq (fun n:ℕ=>A n (rawTopNativeLiftedCellRead432 E n x c) (q n t))):
    CauchySeq (fun n:ℕ=>rawTopNativeTensorSubst432 (T n) (A n) (r n) (q n)):=by
  classical
  have hTail:Tendsto (fun P:ℕ=>2*(H*K^k*Real.exp (-ρ*((P:ℝ)-(R0:ℝ))))) atTop (𝓝 0):=by
    have hP:Tendsto (fun P:ℕ=>(P:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
    have hh:Tendsto (fun P:ℕ=>(P:ℝ)-(R0:ℝ)) atTop atTop:=by
      simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-(R0:ℝ)) hP
    have h:Tendsto (fun P:ℕ=>-ρ*((P:ℝ)-(R0:ℝ))) atTop atBot:=Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hρ) hh
    have he:(fun P:ℕ=>2*(H*K^k*Real.exp (-ρ*((P:ℝ)-(R0:ℝ)))))=(fun P:ℕ=> (2*H*K^k)*Real.exp (-ρ*((P:ℝ)-(R0:ℝ)))):=by funext P;ring
    rw [he]
    simpa using (Real.tendsto_exp_atBot.comp h).const_mul (2*H*K^k)
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hsmall:∀ᶠ P:ℕ in atTop,2*(H*K^k*Real.exp (-ρ*((P:ℝ)-(R0:ℝ))))<ε/2:=
    (tendsto_order.mp hTail).2 _ (by positivity)
  obtain ⟨P,hP⟩:=eventually_atTop.mp (hsmall.and (eventually_ge_atTop R0))
  have hPR:R0≤P:=(hP P le_rfl).2
  have htP:2*(H*K^k*Real.exp (-ρ*((P:ℝ)-(R0:ℝ))))<ε/2:=(hP P le_rfl).1
  let W:=RawTopNativeDirectWindow432 P×C
  let V:=Fin k→W
  let δ:=ε/(4*(1+(Fintype.card V:ℝ)))
  have hδ:0<δ:=by unfold δ;positivity
  let S:=fun v:V=>fun n:ℕ=>T n (r n) (fun t=>rawTopNativeLiftedCellRead432 E n (rawTopNativeDirectWindowCoord432 P (v t).1) (v t).2)*
    ∏t:Fin k,A n (rawTopNativeLiftedCellRead432 E n (rawTopNativeDirectWindowCoord432 P (v t).1) (v t).2) (q n t)
  have hS(v:V):CauchySeq (S v):=((hT _ _).tendsto_limUnder.mul (rawTopNativeFiniteProductCauchy432 _ (fun t=>hA _ _ t)).tendsto_limUnder).cauchySeq
  have hg(v:V):∃a:ℕ,∀u≥a,∀v'≥a,dist (S v u) (S v v')<δ:=Metric.cauchySeq_iff.mp (hS v) δ hδ
  choose a ha using hg
  obtain ⟨T0,hCap⟩:=eventually_atTop.mp (hRoot.and hMatrix)
  let T1:=T0+2*P+∑v:V,a v
  refine ⟨T1,?_⟩
  intro n hn m hm
  have hPn:2*P<(MC n):=by change 2*P<n+1;unfold T1 at hn;omega
  have hPm:2*P<(MC m):=by change 2*P<m+1;unfold T1 at hm;omega
  let e:=rawTopNativeDirectCellWindow432 (E n) P hPn
  let f:=rawTopNativeDirectCellWindow432 (E m) P hPm
  have he(w:W):e w=rawTopNativeLiftedCellRead432 E n (rawTopNativeDirectWindowCoord432 P w.1) w.2:=rfl
  have hf(w:W):f w=rawTopNativeLiftedCellRead432 E m (rawTopNativeDirectWindowCoord432 P w.1) w.2:=rfl
  have hCn:=hCap n (by unfold T1 at hn;omega)
  have hCm:=hCap m (by unfold T1 at hm;omega)
  have hFarN(i:I n)(hi:∀w:W,e w≠i):(P:ℝ)-(R0:ℝ)≤dist (r0 n (r n)) (E n i).1:=by
    have h:=rawTopNativeDirectCellWindowOutsideFar432 (E n) P hPn i hi
    linarith [dist_triangle (0:NativeSite (MC n)) (r0 n (r n)) (E n i).1,hCn.1.1]
  have hFarM(i:I m)(hi:∀w:W,f w≠i):(P:ℝ)-(R0:ℝ)≤dist (r0 m (r m)) (E m i).1:=by
    have h:=rawTopNativeDirectCellWindowOutsideFar432 (E m) P hPm i hi
    linarith [dist_triangle (0:NativeSite (MC m)) (r0 m (r m)) (E m i).1,hCm.1.1]
  have hErr(v:V):|T n (r n) (fun t=>e (v t))*∏t:Fin k,A n (e (v t)) (q n t)-
      T m (r m) (fun t=>f (v t))*∏t:Fin k,A m (f (v t)) (q m t)|≤δ:=by
    have hle:a v≤T1:=by
      have h:=Finset.single_le_sum (f:=a) (fun _ _=>Nat.zero_le _) (Finset.mem_univ v)
      unfold T1;omega
    simp_rw [he,hf]
    exact (ha v n (hle.trans hn) m (hle.trans hm)).le
  have hh:=rawTopNativeTensorSubstitutionCrossWindow432 e f (r0 n) (r0 m) (fun i=>(E n i).1) (fun i=>(E m i).1)
    (T n) (T m) (A n) (A m) (r n) (r m) (q n) (q m) ρ H K ((P:ℝ)-(R0:ℝ)) δ hρ.le hK
    hCn.1.2 hCm.1.2 hCn.2 hCm.2 hFarN hFarM hErr
  rw [Real.dist_eq]
  refine hh.trans_lt ?_
  have hd:(Fintype.card V:ℝ)*δ<ε/2:=by
    calc
      _≤(1+(Fintype.card V:ℝ))*δ:=mul_le_mul_of_nonneg_right (by linarith) hδ.le
      _=ε/4:=by unfold δ;field_simp [show (1+(Fintype.card V:ℝ):ℝ)≠0 by positivity] <;> ring
      _<ε/2:=by linarith
  linarith
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeFiniteProductCauchy432
#print axioms Step17Source.Occupied.Marked.rawTopNativePhysicalTensorSubstitutionCauchy432
