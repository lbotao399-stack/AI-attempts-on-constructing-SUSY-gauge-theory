import ActualCompactPrimitiveIBP432
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

open Filter Set MeasureTheory Metric
open scoped Topology ContDiff Interval
namespace ActualCompactPrimitiveIBP
noncomputable section

def actualPrimitiveCutoff (R : ℝ) (hR : 0<R) : ContDiffBump (0:ℝ) :=
  ⟨R/4,R/2,by positivity,by linarith⟩

def actualPrimitiveQ (R : ℝ) (hR : 0<R) (n : ℕ) (t : ℝ) : ℝ :=
  actualPrimitiveCutoff R hR t * (t^n/(n.factorial:ℝ))

theorem actualPrimitiveQCutoffJets (R : ℝ) (hR : 0<R) (n : ℕ) :
    ContDiff ℝ ∞ (actualPrimitiveQ R hR n) ∧
    tsupport (actualPrimitiveQ R hR n)⊆closedBall (0:ℝ) (R/2) ∧
    (∀ j,iteratedDeriv j (actualPrimitiveQ R hR n) R=0) ∧
    (∀ j<n,iteratedDeriv j (actualPrimitiveQ R hR n) 0=0) ∧
    iteratedDeriv n (actualPrimitiveQ R hR n) 0=1 := by
  let b := actualPrimitiveCutoff R hR
  let q := actualPrimitiveQ R hR n
  have hq : ContDiff ℝ ∞ q := by
    exact b.contDiff.mul ((contDiff_id.pow n).div_const (n.factorial:ℝ))
  have hs : tsupport q⊆closedBall (0:ℝ) (R/2) := by
    refine closure_minimal ?_ isClosed_closedBall
    intro t ht
    by_contra hn
    have hnot : t∉Function.support b := by
      intro hb
      have hb' := subset_tsupport b hb
      rw [b.tsupport_eq] at hb'
      exact hn (by simpa [b,actualPrimitiveCutoff] using hb')
    have hb0 : b t=0 := by simpa [Function.mem_support] using hnot
    exact ht (by change b t * (t^n/(n.factorial:ℝ))=0; rw [hb0,zero_mul])
  have hnear0 : q=ᶠ[𝓝 (0:ℝ)] fun t:ℝ=>t^n/(n.factorial:ℝ) := by
    filter_upwards [b.eventuallyEq_one] with t ht
    change b t*(t^n/(n.factorial:ℝ))=_
    have hval : b t = 1 := by simpa using ht
    rw [hval,one_mul]
  have hnearR : q=ᶠ[𝓝 R] (fun _ : ℝ=>0) := by
    have hmem : R∈(closedBall (0:ℝ) (R/2))ᶜ := by
      simp [Metric.mem_closedBall,Real.dist_eq,abs_of_pos hR]
      linarith
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hmem] with t ht
    exact image_eq_zero_of_notMem_tsupport (fun hin=>ht (hs hin))
  refine ⟨hq,hs,?_,?_,?_⟩
  · intro j
    rw [hnearR.iteratedDeriv_eq j]
    simp
  · intro j hj
    rw [hnear0.iteratedDeriv_eq j,iteratedDeriv_div_const,iteratedDeriv_fun_pow_zero]
    simp [ne_of_lt hj]
  · rw [hnear0.iteratedDeriv_eq n,iteratedDeriv_div_const,iteratedDeriv_fun_pow_zero]
    simp [Nat.factorial_ne_zero]

theorem actualCompactCutoffIBP (R : ℝ) (hR : 0<R) (n : ℕ)
    (φ : ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ) (x : ℝ) :
    (∫ t in (0:ℝ)..R,actualPrimitiveQ R hR n t*iteratedDeriv (n+1) φ (x-t))=
      φ x+∫ t in (0:ℝ)..R,iteratedDeriv (n+1) (actualPrimitiveQ R hR n) t*φ (x-t) := by
  obtain ⟨hq,_,hRj,h0j,hn⟩ := actualPrimitiveQCutoffJets R hR n
  have hd (f : ℝ→ℝ) (hf : ContDiff ℝ ∞ f) (j : ℕ) (t : ℝ) :
      HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j+1) f t) t := by
    rw [iteratedDeriv_succ]
    have hlt : (j:ℕ∞ω) < ∞ := by
      change ((j:ℕ∞):ℕ∞ω) < ∞
      exact WithTop.coe_lt_coe.mpr (ENat.coe_lt_top j)
    exact (hf.differentiable_iteratedDeriv j hlt t).hasDerivAt
  have h := actualCompactPrimitiveFinite
    (fun j=>iteratedDeriv j (actualPrimitiveQ R hR n)) (fun j=>iteratedDeriv j φ)
    R x n (fun j=>hq.continuous_iteratedDeriv j (by
      change ((j:ℕ∞):ℕ∞ω) ≤ ∞
      exact WithTop.coe_le_coe.mpr le_top))
    (fun j=>hφ.continuous_iteratedDeriv j (by
      change ((j:ℕ∞):ℕ∞ω) ≤ ∞
      exact WithTop.coe_le_coe.mpr le_top)) (hd _ hq) (hd _ hφ)
    (fun j _=>hRj j) h0j hn
  simpa only [iteratedDeriv_zero] using h
end
end ActualCompactPrimitiveIBP
#print axioms ActualCompactPrimitiveIBP.actualPrimitiveQCutoffJets
#print axioms ActualCompactPrimitiveIBP.actualCompactCutoffIBP
