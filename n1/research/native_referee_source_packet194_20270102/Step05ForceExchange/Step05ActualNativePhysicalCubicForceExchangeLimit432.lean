import Step05ActualNativePhysicalTensorSubstitutionCauchy432
import Step05ActualNativePhysicalRootSumCauchy432
import Step05ActualNativeFixedNumberedRootMass432
import Step05ActualNativeCubicExchangePolynomial432
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators Matrix Topology
open Filter
local notation "MC" n=>n+1
local instance forceLimitM(n:ℕ):NeZero (MC n):=⟨Nat.succ_ne_zero n⟩
local instance forceLimitMetric(n:ℕ):PseudoMetricSpace (NativeSite (MC n)):=nativeCoarseMetric (MC n)
set_option maxHeartbeats 2000000

theorem rawTopNativePhysicalFixedNumberedRootSumCauchy432
    {R I:ℕ→Type}[∀n,Fintype (R n)][∀n,DecidableEq (R n)][∀n,Fintype (I n)][∀n,DecidableEq (I n)]
    {C:Type}[Fintype C]{k:ℕ}
    (E:∀n:ℕ,R n≃NativeSite (MC n)×C)(i0:∀n:ℕ,I n→NativeSite (MC n))
    (T:∀n:ℕ,R n→(Fin k→I n)→ℝ)(q:∀n:ℕ,Fin k→I n)(s:Fin k)
    (ρ B:ℝ)(hρ:0<ρ)(hB:0≤B)(R0:ℕ)
    (hPin:∀ᶠ n:ℕ in atTop,dist (0:NativeSite (MC n)) (i0 n (q n s))≤R0 ∧
      rawTopNativePinnedTensorMass432 (fun r=>(E n r).1) (i0 n) ρ (T n) s (q n s)≤B)
    (hT:∀x:Fin 4→ℤ,∀c:C,CauchySeq
      (fun n:ℕ=>T n ((E n).symm (fun j=>(x j:ZMod (MC n)),c)) (q n))):
    CauchySeq (fun n:ℕ=>∑r:R n,T n r (q n)):=by
  apply rawTopNativePhysicalRootSumCauchy432 E (fun n=>i0 n (q n s)) (fun n r=>T n r (q n)) ρ B hρ hB R0 _ hT
  filter_upwards [hPin] with n hn
  exact ⟨hn.1,by simpa only [dist_comm] using rawTopNativeFixedNumberedRootMass432 (fun r=>(E n r).1) (i0 n) ρ hρ.le (T n) B s (q n) hn.2⟩

/-- Every one of the three literal numbered force insertions has the
same rooted complete sum. No equality of repeated labels is used. -/
theorem rawTopNativePhysicalRestrictedCubicForceCauchy432
    {R I J:ℕ→Type}[∀n,Fintype (R n)][∀n,DecidableEq (R n)][∀n,Fintype (J n)][∀n,DecidableEq (J n)]
    [∀n,Fintype (I n)]
    {C:Type}[Fintype C]
    (E:∀n:ℕ,R n≃NativeSite (MC n)×C)(j0:∀n:ℕ,J n→NativeSite (MC n))
    (T:∀n:ℕ,R n→(Fin 3→J n)→ℝ)(e:∀n:ℕ,I n↪J n)
    (i:∀n:ℕ,I n)(a b:∀n:ℕ,J n)(ρ B:ℝ)(hρ:0<ρ)(hB:0≤B)(R0:ℕ)
    (hPin:∀ᶠ n:ℕ in atTop,dist (0:NativeSite (MC n)) (j0 n (e n (i n)))≤R0 ∧
      ∀s:Fin 3,rawTopNativePinnedTensorMass432 (fun r=>(E n r).1) (j0 n) ρ (T n) s (e n (i n))≤B)
    (hT:∀x:Fin 4→ℤ,∀c:C,∀s:Fin 3,CauchySeq
      (fun n:ℕ=>T n ((E n).symm (fun j=>(x j:ZMod (MC n)),c))
        (rawTopNativeCubicForceInsert432 s (e n (i n)) (a n) (b n)))):
    CauchySeq (fun n:ℕ=>rawTopNativeRestrictedCubicForceKernel432 (T n) (e n) (i n) (a n) (b n)):=by
  classical
  let q:=fun (s:Fin 3) (n:ℕ)=>rawTopNativeCubicForceInsert432 s (e n (i n)) (a n) (b n)
  have hC(s:Fin 3):CauchySeq (fun n:ℕ=>∑r:R n,T n r (q s n)):=by
    apply rawTopNativePhysicalFixedNumberedRootSumCauchy432 E j0 T (q s) s ρ B hρ hB R0 _ (fun x c=>hT x c s)
    filter_upwards [hPin] with n hn
    have he:q s n s=e n (i n):=rawTopNativeCubicForceInsertOwn432 _ _ _ _
    simpa only [he] using And.intro hn.1 (hn.2 s)
  choose L hL using fun s=>cauchySeq_tendsto_of_complete (hC s)
  have hh: CauchySeq (fun n:ℕ=>∑s:Fin 3,∑r:R n,T n r (q s n)):=
    (tendsto_finsetSum Finset.univ (fun s _=>hL s)).cauchySeq
  have he:(fun n:ℕ=>rawTopNativeRestrictedCubicForceKernel432 (T n) (e n) (i n) (a n) (b n))=
      (fun n:ℕ=>∑s:Fin 3,∑r:R n,T n r (q s n)):=by
    funext n
    unfold rawTopNativeRestrictedCubicForceKernel432 rawTopNativeCubicPinnedForceTensor432
    exact Finset.sum_comm
  rw [he]
  exact hh

/-- Same literal quartic exchange, with its true single internal
inverse row and both original ordered external pairs. -/
theorem rawTopNativePhysicalCubicExchangeCauchy432
    {I J:ℕ→Type}[∀n,Fintype (I n)][∀n,DecidableEq (I n)][∀n,Fintype (J n)][∀n,DecidableEq (J n)]
    {C:Type}[Fintype C]
    (E:∀n:ℕ,I n≃NativeSite (MC n)×C)
    (F:∀n:ℕ,I n→J n→J n→ℝ)(G:∀n:ℕ,Matrix (I n) (I n) ℝ)
    (i:∀n:ℕ,I n)(a b c d:∀n:ℕ,J n)(ρ H K:ℝ)(hρ:0<ρ)(hH:0≤H)(hK:0≤K)(R0:ℕ)
    (hG:∀ᶠ n:ℕ in atTop,dist (0:NativeSite (MC n)) (E n (i n)).1≤R0 ∧
      (∑j:I n,|G n (i n) j| *Real.exp (ρ*dist (E n (i n)).1 (E n j).1))≤H)
    (hF:∀ᶠ n:ℕ in atTop,∀j:I n,|F n j (c n) (d n)|≤K)
    (hFl:CauchySeq (fun n:ℕ=>F n (i n) (a n) (b n)))
    (hFr:∀x:Fin 4→ℤ,∀s:C,CauchySeq
      (fun n:ℕ=>F n (rawTopNativeLiftedCellRead432 E n x s) (c n) (d n)))
    (hGc:∀x:Fin 4→ℤ,∀s:C,CauchySeq
      (fun n:ℕ=>G n (i n) (rawTopNativeLiftedCellRead432 E n x s))):
    CauchySeq (fun n:ℕ=>rawTopNativeCubicExchangeTensor432 (F n) (G n) (i n) (a n) (b n) (c n) (d n)):=by
  classical
  let T:=fun (n:ℕ) (r:Unit) (v:Fin 1→I n)=>G n (i n) (v 0)
  let A:=fun (n:ℕ) (j:I n) (_:Unit)=>F n j (c n) (d n)
  have hC:CauchySeq (fun n:ℕ=>rawTopNativeTensorSubst432 (T n) (A n) () (fun _:Fin 1=>())):=by
    apply rawTopNativePhysicalTensorSubstitutionCauchy432 1 E (fun n _=>(E n (i n)).1) T A
      (fun _=>()) (fun _ _=>()) ρ H K hρ hH hK R0
    · filter_upwards [hG] with n hn
      refine ⟨hn.1,?_⟩
      unfold rawTopNativeTensorRootWeight432 T
      -- The one numbered internal slot is equivalent to the original
      -- single actual physical joint slot, no extra cardinal.
      let eqv:(Fin 1→I n)≃I n:=(Equiv.funUnique (Fin 1) (I n))
      have he:=Fintype.sum_equiv eqv (fun v=>|G n (i n) (v 0)| *∏t:Fin 1,Real.exp (ρ*dist (E n (i n)).1 (E n (v t)).1))
        (fun j=>|G n (i n) j| *Real.exp (ρ*dist (E n (i n)).1 (E n j).1)) (fun v=>by simp [eqv])
      exact he.le.trans hn.2
    · filter_upwards [hF] with n hn
      intro j _;exact hn j
    · intro x s;exact hGc (x 0) (s 0)
    · intro x s _;exact hFr x s
  have he:(fun n:ℕ=>rawTopNativeCubicExchangeTensor432 (F n) (G n) (i n) (a n) (b n) (c n) (d n))=
      (fun n:ℕ=>F n (i n) (a n) (b n)*rawTopNativeTensorSubst432 (T n) (A n) () (fun _:Fin 1=>())):=by
    funext n
    unfold rawTopNativeCubicExchangeTensor432 rawTopNativeTensorSubst432 T A
    simp only [Fin.prod_univ_one,Finset.mul_sum]
    let eqv:(Fin 1→I n)≃I n:=Equiv.funUnique (Fin 1) (I n)
    symm
    exact Fintype.sum_equiv eqv
      (fun v=>F n (i n) (a n) (b n)*(G n (i n) (v 0)*F n (v 0) (c n) (d n)))
      (fun j=>F n (i n) (a n) (b n)*G n (i n) j*F n j (c n) (d n))
      (fun v=>by simp [eqv,mul_assoc])
  rw [he]
  exact (hFl.tendsto_limUnder.mul hC.tendsto_limUnder).cauchySeq
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativePhysicalRestrictedCubicForceCauchy432
#print axioms Step17Source.Occupied.Marked.rawTopNativePhysicalCubicExchangeCauchy432
