import ActualOldOrdinaryGramPhysicalUnitary432
import ActualOldOrdinaryGramOperatorSchwarz432
/-! Continuity at the isolated real origin pays the same quadratic
floor and Hermitian law, not a fitted p=0 inverse. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix Complex Filter
open scoped BigOperators Matrix.Norms.L2Operator ComplexConjugate Topology
set_option maxHeartbeats 1200000
theorem actualOldOrdinaryGramOriginClosure432{I:Type*}[Fintype I][DecidableEq I]
    (A:HistMomentum→Matrix I I ℂ)(δ:ℝ)(w:ℝ)(hw:0<w)
    (hA:∀i j,DifferentiableOn ℂ (fun p=>A p i j) (actualHistoryComplexBox432 w))
    (hf:∀(x:Fin 4→ℝ),x≠0→(∀i,|x i|≤Real.pi)→∀v:I→ℂ,
      δ*actualOldOrdinaryGramL2Vec432 v^2≤(dotProduct (star v) (A (actualHistoryRealEmbed432 x)*ᵥ v)).re)
    (hHerm:∀(x:Fin 4→ℝ),x≠0→(∀i,|x i|≤Real.pi)→(A (actualHistoryRealEmbed432 x))ᴴ=A (actualHistoryRealEmbed432 x)):
    (∀v:I→ℂ,δ*actualOldOrdinaryGramL2Vec432 v^2≤(dotProduct (star v) (A 0*ᵥ v)).re) ∧ (A 0)ᴴ=A 0:=by
  let x:ℕ→Fin 4→ℝ:=fun n i=>if i=0 then ((n:ℝ)+1)⁻¹ else 0
  let z:ℕ→HistMomentum:=fun n=>actualHistoryRealEmbed432 (x n)
  have hxn(n:ℕ):x n≠0:=by
    intro he
    have h:=congrFun he (0:Fin 4)
    simp [x] at h
    have hn:0≤(n:ℝ):=by positivity
    linarith
  have hxπ(n:ℕ)(i:Fin 4):|x n i|≤Real.pi:=by
    by_cases hi:i=0
    · simp [x,hi,abs_of_nonneg (show 0≤((n:ℝ)+1)⁻¹ by positivity)]
      have h:((n:ℝ)+1)⁻¹≤1:=by have hh:=inv_anti₀ (show 0<(1:ℝ) by norm_num) (show 1≤(n:ℝ)+1 by linarith [show 0≤(n:ℝ) by positivity]);simpa using hh
      exact h.trans (by linarith [Real.pi_gt_three])
    · simp [x,hi,Real.pi_pos.le]
  have hz:Tendsto z atTop (𝓝 0):=by
    apply tendsto_pi_nhds.mpr
    intro i
    by_cases hi:i=0
    · have hbase:Tendsto (fun n:ℕ=>(n:ℝ)+1) atTop atTop:=by
        simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one] using
          (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 1)
      have h:=tendsto_inv_atTop_zero.comp hbase
      have hc:=Complex.continuous_ofReal.continuousAt.tendsto.comp h
      simpa [z,x,hi,actualHistoryRealEmbed432,Function.comp_def] using hc
    · simp [z,x,hi,actualHistoryRealEmbed432]
  have hbox(n:ℕ):z n∈actualHistoryComplexBox432 w:=by
    intro i
    simp only [z,actualHistoryRealEmbed432,Complex.ofReal_re,Complex.ofReal_im,abs_zero]
    exact ⟨(hxπ n i).trans_lt (by linarith),hw⟩
  have hzero:(0:HistMomentum)∈actualHistoryComplexBox432 w:=by
    intro i;simp [hw,show 0<Real.pi+w by positivity]
  have hentry(i j:I):Tendsto (fun n=>A (z n) i j) atTop (𝓝 (A 0 i j)):=
    ((hA i j 0 hzero).continuousWithinAt).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hz,Filter.Eventually.of_forall hbox⟩)
  have hMat:Tendsto (fun n=>A (z n)) atTop (𝓝 (A 0)):=by
    apply tendsto_pi_nhds.mpr;intro i;apply tendsto_pi_nhds.mpr;intro j;exact hentry i j
  constructor
  · intro v
    have hlim:Tendsto (fun n=>(dotProduct (star v) (A (z n)*ᵥ v)).re) atTop (𝓝 (dotProduct (star v) (A 0*ᵥ v)).re):=by
      have hc:Continuous (fun B:Matrix I I ℂ=>(dotProduct (star v) (B*ᵥ v)).re):=by
        unfold dotProduct Matrix.mulVec
        fun_prop
      exact hc.continuousAt.tendsto.comp hMat
    exact ge_of_tendsto hlim (Filter.Eventually.of_forall (fun n=>hf (x n) (hxn n) (hxπ n) v))
  · ext i j
    have hlim1:Tendsto (fun n=>conj (A (z n) j i)) atTop (𝓝 (conj (A 0 j i))):=Complex.continuous_conj.continuousAt.tendsto.comp (hentry j i)
    have he:∀n,conj (A (z n) j i)=A (z n) i j:=by
      intro n
      exact congrFun (congrFun (hHerm (x n) (hxn n) (hxπ n)) i) j
    change conj (A 0 j i)=A 0 i j
    exact tendsto_nhds_unique (hlim1.congr' (Filter.Eventually.of_forall he)) (hentry i j)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryGramOriginClosure432
