import XuGap.ActualCommonRNSpectralActualCut
noncomputable section
open Set MeasureTheory Filter Topology
open scoped InnerProductSpace BigOperators ComplexConjugate
namespace XuGap
variable (G:ℕ→ℕ→ℂ)
  (hH:∀ i j,conj (G i j)=G j i)
  (hP:∀ n:ℕ,∀ a:Fin n→ℂ,0≤(∑ i,∑ j,conj (a i)*a j*G i j).re)

/-- Uniform actual contractions and basis convergence extend to the
entire canonical Gram completion, by the actual free roster density. -/
theorem actualGramFiberStrongOfBasis:
    letI:=actualGramFiberNorm G hH hP
    letI:=actualGramFiberInner G hH hP
    ∀ (T:ℕ→actualGramFiber G hH hP→L[ℂ]actualGramFiber G hH hP)
      (E:actualGramFiber G hH hP→L[ℂ]actualGramFiber G hH hP),
      (∀ n v,‖T n v‖≤‖v‖)→(∀ v,‖E v‖≤‖v‖)→
      (∀ i,Tendsto (fun n=>T n (actualGramFiberBasis G hH hP i)) atTop (𝓝 (E (actualGramFiberBasis G hH hP i))))→
      ∀ v,Tendsto (fun n=>T n v) atTop (𝓝 (E v)):=by
  letI:=actualGramFiberNorm G hH hP
  letI:=actualGramFiberInner G hH hP
  intro T E hT hE hBasis
  let L:=actualGramFiberWordLinear G hH hP
  have hF:∀ a:ℕ→₀ℂ,Tendsto (fun n=>T n (L a)) atTop (𝓝 (E (L a))) :=by
    intro a
    induction a using Finsupp.induction_linear with
    | zero=>simp
    | add a b ha hb=>
      simpa only [map_add] using ha.add hb
    | single i c=>
      rw [←Finsupp.smul_single_one]
      simp only [map_smul]
      exact tendsto_const_nhds.smul (hBasis i) (c:=c)
  intro v
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨a,ha⟩:∃ a:ℕ→₀ℂ,dist v (L a)<ε/3:=by
    obtain ⟨a,ha⟩:=(actualGramFiber_dense G hH hP).exists_dist_lt v (by positivity:0<ε/3)
    exact ⟨a,ha⟩
  obtain ⟨N,hN⟩:=Metric.tendsto_atTop.1 (hF a) (ε/3) (by positivity)
  refine ⟨N,fun n hn=>?_⟩
  have h1:dist (T n v) (T n (L a))≤dist v (L a):=by
    simp only [dist_eq_norm,←map_sub]
    exact hT n _
  have h2:dist (E (L a)) (E v)≤dist v (L a):=by
    rw [dist_comm (E (L a)) (E v)]
    simp only [dist_eq_norm,←map_sub]
    exact hE _
  have htri := dist_triangle (T n v) (T n (L a)) (E v)
  have htri' := dist_triangle (T n (L a)) (E (L a)) (E v)
  have hh:=hN n hn
  linarith only [htri,htri',h1,h2,ha,hh]

#print axioms XuGap.actualGramFiberStrongOfBasis
end XuGap
