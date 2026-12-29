import XuGap.ActualOriginalWindowGaugeFourierKernel
namespace XuGap
noncomputable section
/-- Actual conjugate-paired folded torus Fourier source supports a
real gradient potential: every nonzero curl-null mode is the exact
physical discrete gradient and its scalar coefficient obeys the
same conjugation. No separately chosen real potential per chart. -/
theorem actualWindowGaugeFourierReality {Ω:Type}
    (r:Ω→Ω) (p u:Ω→Fin 4→ℂ)
    (hp:∀ k,p k≠0)
    (hcurl:∀ k i j,p k i*u k j-p k j*u k i=0)
    (hpR:∀ k i,p (r k) i=star (p k i))
    (huR:∀ k i,u (r k) i=star (u k i)):
    ∃ t:Ω→ℂ,(∀ k i,u k i=t k*p k i) ∧ ∀ k,t (r k)=star (t k):=by
  choose t ht using fun k=>actualWindowGaugeFourierKernel (p k) (u k) (hp k) (hcurl k)
  refine ⟨t,ht,?_⟩
  intro k
  apply actualWindowGaugeFourierKernel_unique (p (r k)) (hp (r k))
  intro i
  rw [←ht (r k) i,huR,ht k i,star_mul,hpR]
  rw [mul_comm]
#print axioms actualWindowGaugeFourierReality
end
end XuGap
