import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Complex.Basic

/-!
Finite charge and half-overlap algebra.

In the port's complex color coordinates K is the spin intertwiner with the
symmetric color pairing. Γ is the chirality matrix and S is the Wilson
polarity. The physical charge is −KΓ. All transposes in the skew law are
ordinary transposes. No inverse of a Dirac matrix is used.
-/

set_option autoImplicit false
noncomputable section
namespace Actual1655
open scoped Matrix

variable {ι : Type*}

/-- Entrywise complex conjugation, without transpose. -/
def chargeCC (X : Matrix ι ι ℂ) : Matrix ι ι ℂ := X.map (starRingEnd ℂ)

theorem chargeCC_twice (X : Matrix ι ι ℂ) : chargeCC (chargeCC X) = X := by
  apply Matrix.ext
  intro i j
  exact star_star (X i j)

variable [Fintype ι]

theorem chargeCC_mul (X Y : Matrix ι ι ℂ) :
    chargeCC (X * Y) = chargeCC X * chargeCC Y := by
  unfold chargeCC
  rw [Matrix.map_mul]

/-- Self-adjointness is written as Xᵀ = bar X to keep the assumptions
in entrywise form. The first hypothesis says that K is entrywise real. -/
theorem chargeTranspose {K X : Matrix ι ι ℂ}
    (realK : chargeCC K = K) (selfX : Xᵀ = chargeCC X)
    (inter : X * K = K * chargeCC X) : Xᵀ * K = K * X := by
  have h := congrArg chargeCC inter
  rw [chargeCC_mul, chargeCC_mul, chargeCC_twice, realK] at h
  rw [selfX]
  exact h

theorem chargeProductSkew {K X : Matrix ι ι ℂ} (sk : Kᵀ = -K)
    (inter : Xᵀ * K = K * X) : (K * X)ᵀ = -(K * X) := by
  rw [Matrix.transpose_mul, sk, mul_neg, inter]

def majoranaCharge (K Γ : Matrix ι ι ℂ) : Matrix ι ι ℂ := -(K * Γ)

theorem majoranaChargeSkew {K Γ : Matrix ι ι ℂ} (sk : Kᵀ = -K)
    (inter : Γᵀ * K = K * Γ) : (majoranaCharge K Γ)ᵀ = -(majoranaCharge K Γ) := by
  rw [majoranaCharge, Matrix.transpose_neg, chargeProductSkew sk inter]

variable [DecidableEq ι]

def halfDirac (Γ S : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (1 / 2 : ℂ) • (1 + Γ * S)

omit [Fintype ι] in
theorem chargeProjectorNormalization (S : Matrix ι ι ℂ) :
    (1 / 2 : ℂ) • (1 + S) + (1 / 2 : ℂ) • (1 + S) = 1 + S := by
  rw [← add_smul, add_halves, one_smul]

/-- A projector intertwiner suffices. This uses the normalization 2P = 1 + S. -/
theorem chargePolarity {K P S : Matrix ι ι ℂ} (hp : P + P = 1 + S)
    (inter : P * K = K * chargeCC P) : S * K = K * chargeCC S := by
  have h : chargeCC (1 + S) = 1 + chargeCC S := by
    unfold chargeCC
    rw [Matrix.map_add _ (map_add (starRingEnd ℂ)),
        Matrix.map_one _ (map_zero (starRingEnd ℂ)) (map_one (starRingEnd ℂ))]
  have t : (P + P) * K = K * chargeCC (P + P) := by
    have d : chargeCC (P + P) = chargeCC P + chargeCC P :=
      Matrix.map_add _ (map_add (starRingEnd ℂ)) P P
    rw [d, add_mul, mul_add, inter]
  rw [hp, h, add_mul, mul_add, one_mul, mul_one] at t
  exact add_left_cancel t

theorem majoranaHalfExpansion {K Γ S : Matrix ι ι ℂ} (sq : Γ * Γ = 1) :
    majoranaCharge K Γ * halfDirac Γ S =
      (1 / 2 : ℂ) • (majoranaCharge K Γ + -(K * S)) := by
  rw [halfDirac, Matrix.mul_smul, mul_add, mul_one, majoranaCharge,
      neg_mul, mul_assoc K Γ, ← mul_assoc Γ Γ, sq, one_mul]

theorem majoranaHalfSkew {K Γ S : Matrix ι ι ℂ} (sk : Kᵀ = -K)
    (g : Γᵀ * K = K * Γ) (s : Sᵀ * K = K * S) (sq : Γ * Γ = 1) :
    (majoranaCharge K Γ * halfDirac Γ S)ᵀ = -(majoranaCharge K Γ * halfDirac Γ S) := by
  rw [majoranaHalfExpansion sq, Matrix.transpose_smul, Matrix.transpose_add,
      majoranaChargeSkew sk g, Matrix.transpose_neg, chargeProductSkew sk s,
      ← neg_add, smul_neg]

/-- A single undivided Majorana kernel, including singular physical D at m = 0. -/
def chargedMass (K Γ S : Matrix ι ι ℂ) (m : ℂ) : Matrix ι ι ℂ :=
  majoranaCharge K Γ * (m • 1 + (1 - m) • halfDirac Γ S)

theorem chargedMassSkew {K Γ S : Matrix ι ι ℂ} (sk : Kᵀ = -K)
    (g : Γᵀ * K = K * Γ) (s : Sᵀ * K = K * S) (sq : Γ * Γ = 1) (m : ℂ) :
    (chargedMass K Γ S m)ᵀ = -(chargedMass K Γ S m) := by
  rw [chargedMass, mul_add, Matrix.mul_smul, Matrix.mul_smul, mul_one,
      Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
      majoranaChargeSkew sk g, majoranaHalfSkew sk g s sq, smul_neg, smul_neg, neg_add]

theorem chargedMassOfProjector {K Γ S P : Matrix ι ι ℂ}
    (sk : Kᵀ = -K) (realK : chargeCC K = K) (sq : Γ * Γ = 1)
    (hg : Γᵀ = chargeCC Γ) (hs : Sᵀ = chargeCC S)
    (g : Γ * K = K * chargeCC Γ) (hp : P + P = 1 + S)
    (p : P * K = K * chargeCC P) (m : ℂ) :
    (chargedMass K Γ S m)ᵀ = -(chargedMass K Γ S m) :=
  chargedMassSkew sk (chargeTranspose realK hg g)
    (chargeTranspose realK hs (chargePolarity hp p)) sq m

theorem chargedMassOne (K Γ S : Matrix ι ι ℂ) :
    chargedMass K Γ S 1 = majoranaCharge K Γ := by
  simp [chargedMass]

theorem chargedMassZero (K Γ S : Matrix ι ι ℂ) :
    chargedMass K Γ S 0 = majoranaCharge K Γ * halfDirac Γ S := by
  simp [chargedMass]

#print axioms chargeCC_twice
#print axioms chargeCC_mul
#print axioms chargeTranspose
#print axioms chargeProductSkew
#print axioms chargeProjectorNormalization
#print axioms chargePolarity
#print axioms majoranaChargeSkew
#print axioms majoranaHalfExpansion
#print axioms majoranaHalfSkew
#print axioms chargedMassSkew
#print axioms chargedMassOfProjector
#print axioms chargedMassOne
#print axioms chargedMassZero

end Actual1655
