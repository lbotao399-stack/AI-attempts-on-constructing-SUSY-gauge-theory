import ActualQReferenceLift432
import Mathlib.Tactic

/-! The two charge-two scalar labels at q are in the literal
fixed-reference two-dimensional charge-two space, not arbitrary
refitted bilinear directions. The actual column equivariance is
the original exact mod-four charge symmetry in reading coordinates. -/
namespace ChargeCalibration
open scoped BigOperators
noncomputable section

def chargeTwo (v : LowEvenIndex → ℂ) : Prop :=
  ∀ p, p ≠ B1Index → p ≠ B2Index → v p = 0

theorem chargeTwo_decompose {v : LowEvenIndex → ℂ} (hv : chargeTwo v) :
    v = v B1Index • evenCoord B1Index + v B2Index • evenCoord B2Index := by
  classical
  funext p
  by_cases h1 : p=B1Index
  · subst p
    simp [evenCoord,B1Index,B2Index]
  by_cases h2 : p=B2Index
  · subst p
    simp [evenCoord,B1Index,B2Index]
  simp [evenCoord,h1,h2,hv p h1 h2]

theorem chargeTwo_smul (c : ℂ) {v : LowEvenIndex → ℂ}
    (hv : chargeTwo v) : chargeTwo (c • v) := by
  intro p h1 h2
  simp [hv p h1 h2]

/-- Sign of the exact discrete chiral transformation on the six
increasing bilinear indices; mixed-chirality pairs have sign +,
the same-chirality antisymmetric pairs sign -. -/
def bilinearChiral (v : LowEvenIndex → ℂ) : LowEvenIndex → ℂ :=
  fun p => if p=B1Index ∨ p=B2Index then -v p else v p

theorem chargeTwo_iff_chiral (v : LowEvenIndex → ℂ) :
    chargeTwo v ↔ bilinearChiral v = -v := by
  constructor
  · intro h
    funext p
    by_cases hp : p=B1Index ∨ p=B2Index
    · simp [bilinearChiral,hp]
    obtain ⟨h1,h2⟩ := not_or.mp hp
    simp [bilinearChiral,hp,h p h1 h2]
  · intro h p h1 h2
    have hp := congrFun h p
    simp only [bilinearChiral,not_or.mpr ⟨h1,h2⟩,if_false,Pi.neg_apply] at hp
    linear_combination hp / 2

/-- E conjugates, rather than changes, this exact action. It is
not assumed that E is diagonal in the bare bilinear coordinates. -/
def readingChiral (C : ActualMinColumns) (v : LowEvenIndex → ℂ) :=
  C.E6 (bilinearChiral (C.E6.symm v))

def readingChargeTwo (C : ActualMinColumns) (v : LowEvenIndex → ℂ) :=
  chargeTwo (C.E6.symm v)

theorem readingChargeTwo_iff (C : ActualMinColumns) (v : LowEvenIndex → ℂ) :
    readingChargeTwo C v ↔ readingChiral C v = -v := by
  rw [readingChargeTwo,chargeTwo_iff_chiral]
  constructor
  · intro h
    simp [readingChiral,h]
  · intro h
    have h' := congrArg C.E6.symm h
    simpa [readingChiral] using h'

/-- Literal source: every full minimal even step is equivariant.
No additional hypothesis on the forward inverse: invertibility
and this identity give forward equivariance. -/
def ActualChargeEquivariance (C : ActualMinColumns) : Prop :=
  ∀ s v, readingChiral C (C.inverse6 s v) =
    C.inverse6 s (readingChiral C v)

theorem forward_chiral (C : ActualMinColumns) (H : ActualChargeEquivariance C)
    (s : ℕ) (v : LowEvenIndex → ℂ) :
    readingChiral C ((C.inverse6 s).symm v) =
      (C.inverse6 s).symm (readingChiral C v) := by
  apply (C.inverse6 s).injective
  rw [← H s,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

theorem fixed_reference_charge_two (C : ActualMinColumns) (H : ActualChargeEquivariance C)
    (r d : ℕ) (aq : ℝ) (u : LowEvenIndex → ℂ) (hu : readingChargeTwo C u) :
    readingChargeTwo C (fixedReferenceVector C.inverse6 r d aq u) := by
  have hs : ∀ c : ℂ, ∀ v, readingChargeTwo C v → readingChargeTwo C (c • v) := by
    intro c v hv
    unfold readingChargeTwo at *
    rw [map_smul]
    exact chargeTwo_smul c hv
  unfold fixedReferenceVector
  generalize hx : (((aq:ℂ)^4)⁻¹ • u) = x
  have htx : readingChargeTwo C x := hx ▸ hs _ _ hu
  clear hx hu u aq
  induction d generalizing x with
  | zero => simpa [orderedInverseEquiv] using htx
  | succ d ih =>
    simp only [orderedInverseEquiv,LinearEquiv.symm_trans,LinearEquiv.trans_apply]
    apply ih
    rw [readingChargeTwo_iff] at htx ⊢
    rw [forward_chiral C H,htx,map_neg]

/-- Each actual q-reference scalar is a fixed-level-zero linear
combination of the two original physical scalar labels, with
coefficients determined by the ACTUAL chronological inverse. -/
theorem fixed_reference_charge_two_expansion (C : ActualMinColumns) (H : ActualChargeEquivariance C)
    (r d : ℕ) (aq : ℝ) (u : LowEvenIndex → ℂ) (hu : readingChargeTwo C u) :
    let v := C.E6.symm (fixedReferenceVector C.inverse6 r d aq u)
    fixedReferenceVector C.inverse6 r d aq u =
      v B1Index • C.E6 (evenCoord B1Index) + v B2Index • C.E6 (evenCoord B2Index) := by
  dsimp
  have h := fixed_reference_charge_two C H r d aq u hu
  have h' := congrArg C.E6 (chargeTwo_decompose h)
  simpa only [LinearEquiv.apply_symm_apply,map_add,map_smul] using h'

/-- Bilinear Ward defect as a linear pairing of the two exact scalar
inputs: zero on the four fixed-reference basis tests implies zero
on all charge-two q-label pairs. Spectator derivative and nested current
term are BOTH included in the supplied defect. -/
theorem two_scalar_ward_transport
    (W : (LowEvenIndex → ℂ) →ₗ[ℂ] (LowEvenIndex → ℂ) →ₗ[ℂ] ℂ)
    (H : ∀ p ∈ ({B1Index,B2Index}:Finset LowEvenIndex),
      ∀ q ∈ ({B1Index,B2Index}:Finset LowEvenIndex),
       W (evenCoord p) (evenCoord q)=0)
    (a b : LowEvenIndex → ℂ) (ha : chargeTwo a) (hb : chargeTwo b) :
    W a b=0 := by
  rw [chargeTwo_decompose ha,chargeTwo_decompose hb]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  have h11 := H B1Index (by simp) B1Index (by simp)
  have h12 := H B1Index (by simp) B2Index (by simp)
  have h21 := H B2Index (by simp) B1Index (by simp)
  have h22 := H B2Index (by simp) B2Index (by simp)
  simp [h11,h12,h21,h22]

end
end ChargeCalibration

#print axioms ChargeCalibration.chargeTwo_decompose
#print axioms ChargeCalibration.forward_chiral
#print axioms ChargeCalibration.fixed_reference_charge_two_expansion
#print axioms ChargeCalibration.two_scalar_ward_transport
