import CyclicMASA
import ExtensionAlgebra

open Set Filter
open scoped InnerProductSpace Topology
namespace DotD12Weak
variable {H K W X : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The weak commutant condition in Sectors Theorem 2(c) is
a set of matrix-coefficient equations on the actual polynomial orbit.
No boundedness of the original fields is assumed. -/
def WeakCommutes (eval : W → H) (mul : W → W → W) (dual : W → W)
    (T : H →L[ℂ] H) : Prop :=
  ∀ a b c, ⟪eval c, T (eval (mul a b))⟫_ℂ =
    ⟪eval (mul (dual a) c), T (eval b)⟫_ℂ

/-- The source's weak equations determine the operator on every
original cyclic word once its vacuum vector is in the ground domain. -/
theorem weak_word_read (eval : W → H) (mul : W → W → W) (dual : W → W)
    (one : W) (η : H) (A : W → H) (T : H →L[ℂ] H)
    (hd : DenseRange eval) (hmul : ∀ a, eval (mul a one) = eval a)
    (hη : T (eval one) = η)
    (hpair : ∀ a c, ⟪eval (mul (dual a) c), η⟫_ℂ = ⟪eval c,A a⟫_ℂ)
    (hT : WeakCommutes eval mul dual T) :
    ∀ a, T (eval a) = A a := by
  intro a
  apply ext_inner_left ℂ
  intro v
  have hr : ∀ v ∈ Set.range eval, ⟪v,T (eval a)⟫_ℂ = ⟪v,A a⟫_ℂ := by
    rintro _ ⟨c,rfl⟩
    have h := hT a one c
    rw [hmul,hη,hpair] at h
    exact h
  exact hd.induction hr (isClosed_eq (continuous_id.inner continuous_const)
    (continuous_id.inner continuous_const)) v

/-- Constancy of the actual forward/backward spectral coefficient
implies invariance of the vector; the Fourier-support step is separate. -/
theorem invariant_from_constant_coefficient (eval : W → H) (hd : DenseRange eval)
    (U : X → H →L[ℂ] H) (v : H)
    (h : ∀ x a, ⟪v,U x (eval a)⟫_ℂ = ⟪v,eval a⟫_ℂ) :
    ∀ x, (U x).adjoint v = v := by
  intro x
  apply ext_inner_right ℂ
  intro w
  have hr : ∀ w ∈ Set.range eval, ⟪(U x).adjoint v,w⟫_ℂ = ⟪v,w⟫_ℂ := by
    rintro _ ⟨a,rfl⟩
    rw [(U x).adjoint_inner_left]
    exact h x a
  exact hd.induction hr (isClosed_eq (continuous_const.inner continuous_id)
    (continuous_const.inner continuous_id)) w

/-- Weak commutant equations pass to a genuine weak matrix limit,
without imposing convergence in the operator norm. -/
theorem weak_commutant_limit {ι : Type*} (l : Filter ι) [NeBot l]
    (eval : W → H) (mul : W → W → W) (dual : W → W)
    (T : ι → H →L[ℂ] H) (S : H →L[ℂ] H)
    (ht : ∀ v w, Tendsto (fun i => ⟪v,T i w⟫_ℂ) l (𝓝 ⟪v,S w⟫_ℂ))
    (hc : ∀ᶠ i in l, WeakCommutes eval mul dual (T i)) :
    WeakCommutes eval mul dual S := by
  intro a b c
  exact tendsto_nhds_unique_of_eventuallyEq
    (ht (eval c) (eval (mul a b)))
    (ht (eval (mul (dual a) c)) (eval b))
    (hc.mono fun i hi => hi a b c)

/-- The defining weak equations are closed under adjoints by
complex conjugation and the actual involution on polynomial words. -/
theorem weak_commutant_adjoint (eval : W → H) (mul : W → W → W) (dual : W → W)
    (hdual : ∀ a, dual (dual a) = a)
    (T : H →L[ℂ] H) (hc : WeakCommutes eval mul dual T) :
    WeakCommutes eval mul dual T.adjoint := by
  intro a b c
  have h := hc (dual a) c b
  rw [hdual] at h
  rw [T.adjoint_inner_right,T.adjoint_inner_right]
  rw [← inner_conj_symm (T (eval c)) (eval (mul a b)),
      ← inner_conj_symm (T (eval (mul (dual a) c))) (eval b)]
  exact congrArg star h.symm

end DotD12Weak
#print axioms DotD12Weak.weak_word_read
#print axioms DotD12Weak.invariant_from_constant_coefficient
#print axioms DotD12Weak.weak_commutant_limit
#print axioms DotD12Weak.weak_commutant_adjoint
