import OsDeriv
import OsLine

/-!
# Differentiating the unitary orbit preserves smoothness and is skew-symmetric
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
open scoped ContDiff
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {V : ℝ → H ≃ₗᵢ[ℂ] H} {f : ℝ → ℂ}

theorem velocity_regular (p : Line V) (v : regularVectors V) :
    velocity V v ∈ regularVectors V := by
  have c : ContDiff ℝ ∞ (fun t => V t (v : H)) := v.property
  have j := (contDiff_infty_iff_deriv.mp c).2
  have e : deriv (fun t => V t (v : H)) = fun t => V t (velocity V v) :=
    funext (fun t => (derivative_translate p (orbit_deriv v) t).deriv)
  rw [e] at j
  exact j

theorem velocity_skew (p : Line V) (u v : regularVectors V) :
    ⟪velocity V u,(v : H)⟫_ℂ = -⟪(u : H),velocity V v⟫_ℂ := by
  have j := (orbit_deriv u).inner ℂ (orbit_deriv v)
  simp only [LinearIsometryEquiv.inner_map_map,p.zero] at j
  have b := j.unique (hasDerivAt_const (0:ℝ) ⟪(u : H),(v : H)⟫_ℂ)
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm];exact b)

def infinitesimal (p : Line V) : Module.End ℂ (regularVectors V) :=
  (-Complex.I) • (velocity V).codRestrict (regularVectors V) (velocity_regular p)

theorem infinitesimal_value (p : Line V) (v : regularVectors V) :
    (infinitesimal p v : H) = (-Complex.I) • velocity V v := rfl

theorem infinitesimal_symmetric (p : Line V) (u v : regularVectors V) :
    ⟪(infinitesimal p u : H),(v : H)⟫_ℂ = ⟪(u : H),(infinitesimal p v : H)⟫_ℂ := by
  rw [infinitesimal_value,infinitesimal_value,inner_smul_left,inner_smul_right,
    map_neg,Complex.conj_I,neg_neg,velocity_skew p,mul_neg,neg_mul]

theorem infinitesimal_derivative (p : Line V) (v : regularVectors V) (s : ℝ) :
    HasDerivAt (fun t => V t v) (Complex.I • V s (infinitesimal p v)) s := by
  rw [infinitesimal_value,map_smul,smul_smul,mul_neg,Complex.I_mul_I,neg_neg,one_smul]
  exact derivative_translate p (orbit_deriv v) s

#print axioms OsReflection.velocity_regular
#print axioms OsReflection.velocity_skew
#print axioms OsReflection.infinitesimal
#print axioms OsReflection.infinitesimal_value
#print axioms OsReflection.infinitesimal_symmetric
#print axioms OsReflection.infinitesimal_derivative
end OsReflection
