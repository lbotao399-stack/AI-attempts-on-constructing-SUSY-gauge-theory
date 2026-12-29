import XuGap.Sprint42TraceContacts
import XuGap.Sprint42DiagonalJets
import Mathlib.Analysis.Complex.Basic

/-!
Null operators (5)-(6) in the neutral scalar channel with two weight-three
charged inputs. The coefficients below are completed contacts. In particular
they need not be limits of the separate bare subtractions.
-/
noncomputable section
namespace XuGap.Sprint42
open scoped Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "M" => Matrix n n ℂ

/-- Strict positivity of the real part of the reflected quadratic form
suffices even at a cutoff where the matrix need not be Hermitian. -/
theorem gram_unit (H : M)
    (h : ∀ v : n → ℂ, v ≠ 0 → 0 < (∑ i, star (v i) * (H *ᵥ v) i).re) :
    IsUnit H.det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro a b hab
  by_contra ne
  have hp := h (a - b) (sub_ne_zero.mpr ne)
  simp [Matrix.mulVec_sub, hab] at hp

/-- The ordering of the two mass inputs is fixed. The last four entries
correspond to 1, Δᵤ, Δᵥ and ∂ᵤ·∂ᵥ on the relative variables. -/
structure Completed (n : Type*) where
  oneHit : Matrix n n ℂ
  constant : Matrix n n ℂ
  first : Matrix n n ℂ
  second : Matrix n n ℂ
  mixed : Matrix n n ℂ

/-- A, B are the completed pair matrices on the two partial restrictions.
The four scalars are integrated relative jets on the full diagonal. -/
def answer (c : Completed n) (A B : M) (z u v w : ℂ) : M :=
  c.oneHitᵀ * A + B * c.oneHit +
    z • c.constant + u • c.first + v • c.second + w • c.mixed

/-- One plateau, three subtracted relative jets, one direct mixed reading.
The quadratic in u vanishes on u=0, the quadratic in v on v=0. -/
def five (c : Completed n) (H A₀ B₀ Bᵤ Aᵥ : M) : M × M × M × M × M :=
  (answer c 0 H 0 0 0 0, answer c A₀ B₀ 1 0 0 0,
   answer c 0 Bᵤ 0 1 0 0, answer c Aᵥ 0 0 0 1 0, answer c 0 0 0 0 0 1)

def recover (H A₀ B₀ Bᵤ Aᵥ : M) (v : M × M × M × M × M) : Completed n :=
  let L := H⁻¹ * v.1
  ⟨L, v.2.1 - (Lᵀ * A₀ + B₀ * L), v.2.2.1 - Bᵤ * L,
    v.2.2.2.1 - Lᵀ * Aᵥ, v.2.2.2.2⟩

theorem recover_completed (c : Completed n) (H A₀ B₀ Bᵤ Aᵥ : M) (h : IsUnit H.det) :
    recover H A₀ B₀ Bᵤ Aᵥ (five c H A₀ B₀ Bᵤ Aᵥ) = c := by
  simp [recover, five, answer, Matrix.nonsing_inv_mul_cancel_left H _ h]

theorem determine_completed (H A₀ B₀ Bᵤ Aᵥ : M) (h : IsUnit H.det) :
    Function.Injective (fun c => five c H A₀ B₀ Bᵤ Aᵥ) := by
  intro c d he
  rw [← recover_completed c H A₀ B₀ Bᵤ Aᵥ h, ← recover_completed d H A₀ B₀ Bᵤ Aᵥ h]
  exact congrArg (recover H A₀ B₀ Bᵤ Aᵥ) he

omit [DecidableEq n] in
theorem direct_mixed (c : Completed n) : answer c 0 0 0 0 0 1 = c.mixed := by
  simp [answer]

namespace Diagonal
variable {k : Type*} [CommRing k]

/-- At (x,x,x), the test ρ(x)η(y)η(z)(y₁-x₁)(z₁-x₁) has four separated
tensor terms. r, d and l give the value, first derivative and Laplacian
of ρ at the point, t is its first coordinate. Both η's are locally one. -/
def axis (d : k) : Fin 4 → k := fun i => if i = 0 then d else 0

def relativeMixed (c : Coeff k) (r d l t : k) : k :=
  let a : Jet k := ⟨r, axis d, l⟩
  let b : Jet k := ⟨r*t, axis (d*t+r), l*t+2*d⟩
  let e : Jet k := ⟨r*t^2, axis (d*t^2+2*r*t), l*t^2+4*d*t+2*r⟩
  let y : Jet k := ⟨t, axis 1, 0⟩
  eval c a y y - eval c b flat y - eval c b y flat + eval c e flat flat

theorem relative_mixed_exact (c : Coeff k) (r d l t : k) :
    relativeMixed c r d l t =
      r * (2*c.traceLap - c.traceFirst - c.traceSecond + c.firstSecond) := by
  simp [relativeMixed, eval, pairing, axis, flat]
  ring

end Diagonal
end XuGap.Sprint42

#print axioms XuGap.Sprint42.gram_unit
#print axioms XuGap.Sprint42.recover_completed
#print axioms XuGap.Sprint42.determine_completed
#print axioms XuGap.Sprint42.direct_mixed
#print axioms XuGap.Sprint42.Diagonal.relative_mixed_exact
