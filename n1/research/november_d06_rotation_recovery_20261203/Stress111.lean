import Mathlib.Tactic.NoncommRing
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Finite-cell recentering, spectral account identities and removal of alternating
components in the double contraction. No claim of a continuum bound or a derivation
of Haar/Berezin integration in Lean. -/
namespace D06R111Stress
/-- Clearing factors of 2 in H Δ⁻ = ∂ᶜ H_except. -/
theorem centerSymbol {K : Type*} [CommRing K] (t s rest : K) (h : t*s=1) :
    (1+t)*(1-s)*rest = (t-s)*rest := by
  have h' : (1+t)*(1-s) = t-s := by
    calc
      _ = 1+t-s-t*s := by ring
      _ = t-s := by rw [h]; ring
  rw [h']

/-- The other-index sums collapse to X=S_ii, Y=Σ v_a S_ai, Z=Σ v_a v_b S_ab.
This holds also for an indefinite or complex bilinear (not Hermitian) pairing. -/
theorem account {K E : Type*} [CommRing K] [AddCommGroup E] [Module K E]
    (b : LinearMap.BilinForm K E) (p : K) (x y : E)
    (h : b x y = b y x) :
    b y y = p^2 * b x x + (b (p • x + y) y - p * b (p • x + y) x) := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [h]; ring

theorem twoAccounts {K E : Type*} [CommRing K] [AddCommGroup E] [Module K E]
    (b : LinearMap.BilinForm K E) (p : K) (x y z : E)
    (hxy : b x y = b y x) (hyz : b y z = b z y) :
    b y y = p^2 * b x x + (b (p • x + y) y - p * b (p • x + y) x) ∧
    b z z = p^2 * b y y + (b (p • y + z) z - p * b (p • y + z) y) :=
  ⟨account b p x y hxy, account b p y z hyz⟩

theorem alternatingContraction {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (a : ι → ι → ℝ) (h : ∀ i j, a i j = -a j i) :
    ∑ i, ∑ j, p i * p j * a i j = 0 := by
  have he : (∑ i, ∑ j, p i * p j * a i j) =
            -(∑ i, ∑ j, p i * p j * a i j) := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    calc p j * p i * a j i = p j * p i * (-a i j) := by rw [h j i]
         _ = -(p i * p j * a i j) := by ring
  linarith
def ac {K : Type*} [Ring K] (x y : K) := x*y+y*x
def comm {K : Type*} [Ring K] (x y : K) := x*y-y*x
/-- Cleared-factor version of moving an arbitrary site smearing through a
Wilson hopping anticommutator, without commuting any color transports. -/
theorem smearAnticom {K : Type*} [Ring K] (f b n : K) :
    ac (ac f b) n - ac f (ac b n) = comm b (comm f n) := by
  unfold ac comm; noncomm_ring
theorem smearSpin {K : Type*} [Ring K] (f s d : K) :
    ac f (comm s d) + ac s (comm f d) = comm (ac f s) d := by
  unfold ac comm; noncomm_ring
#print axioms smearAnticom
#print axioms smearSpin
#print axioms centerSymbol
#print axioms twoAccounts
#print axioms alternatingContraction
end D06R111Stress
