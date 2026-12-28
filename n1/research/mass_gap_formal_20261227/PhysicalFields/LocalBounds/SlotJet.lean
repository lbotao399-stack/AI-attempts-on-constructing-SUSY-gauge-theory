import LocalBounds.IntegrateCurve
/-! Ordinary monomials of the dotted spinor, differentiated along
the upper and lower unipotent curves. -/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate Matrix MatrixGroups
namespace XuGap
open Compose UniformGradient
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {z : Z} {t : ℝ}

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {A : SL2 →* (V ≃ₗ[ℂ] V)} {x y : V} {r : SL2} {P Q : ℂ → SL2} {X Y : Mat2}

def Compose.spinMonomial (n j : ℕ) (z : Z) : ℂ := z.1^(n-j) * z.2^j

theorem Compose.shifted_power (x y : ℂ) (k : ℕ) :
    complexJet (fun u => (x + conj u*y)^k) 0 ((k:ℂ)*x^(k-1)*y) := by
  have h := (((hasDerivAt_id' (0:ℂ)).mul_const (conj y)).const_add (conj x)).pow k
  simpa using jet_star (jet_holo h)

theorem Compose.upper_monomial {n j : ℕ} (hj : j ≤ n) (z : Z) :
    complexJet (fun u => spinMonomial n j (dottedImage (curveE u) z)) 0
      (((n:ℂ)-j) * spinMonomial n (j+1) z) := by
  simp only [spinMonomial,curve_e_image]
  have e := jet_mul_const (shifted_power z.1 z.2 (n-j)) (z.2^j)
  rw [zero_mul,Nat.cast_sub hj,show n-j-1 = n-(j+1) by omega] at e
  convert e using 1
  ring

theorem Compose.lower_monomial {n j : ℕ} (hj : j ≤ n) (z : Z) :
    complexJet (fun u => spinMonomial n j (dottedImage (curveF u) z)) 0
      ((j:ℂ) * spinMonomial n (j-1) z) := by
  simp only [spinMonomial,curve_f_image]
  have e := jet_const_mul (z.1^(n-j)) (shifted_power z.2 z.1 j)
  rw [mul_zero] at e
  cases j with
  | zero => simpa using e
  | succ j =>
    rw [show n-(j+1-1) = n-(j+1)+1 by omega,pow_succ]
    convert e using 1
    ring

#print axioms XuGap.Compose.shifted_power
#print axioms XuGap.Compose.upper_monomial
#print axioms XuGap.Compose.lower_monomial
end XuGap
