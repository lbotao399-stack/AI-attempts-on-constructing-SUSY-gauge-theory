import Exponential
import Charge

/-! Identify the column calculation with matrix powers of the pair operator,
and specialize it to the half-normalized charge pencil. -/
set_option autoImplicit false
noncomputable section
open scoped Matrix
open Finset Majorana1655
namespace Actual1655
variable {I : Type} [LinearOrder I] [Fintype I]

abbrev FockOp (I : Type) := Matrix (Finset I) (Finset I) ℂ
def IsPut (U : I → FockOp I) : Prop :=
  ∀ i p q, U i p q = if i ∈ q then 0 else if p = insert i q then rankSign i q else 0
def IsCoupling (U : I → FockOp I) (Q : Matrix I I ℂ → FockOp I) : Prop :=
  ∀ M, Q M = (2:ℂ)⁻¹ • ∑ i, ∑ j, M i j • (U i * U j)

omit [LinearOrder I] in
theorem sum_vec (f : I → FockOp I) (v : Column I) :
    (∑ i, f i) *ᵥ v = ∑ i, f i *ᵥ v :=
  map_sum (Matrix.mulVec.addMonoidHomLeft v) f Finset.univ

variable (U : I → FockOp I) (Q : Matrix I I ℂ → FockOp I)
variable (hu : IsPut U) (hq : IsCoupling U Q)

include hu in
theorem emission_eq (r : I → ℂ) (v : Column I) : (∑ i, r i • U i) *ᵥ v = emit r v := by
  rw [sum_vec,emit_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [Matrix.smul_mulVec,put_apply U hu]; rfl

include hu hq in
theorem coupling_eq (M : Matrix I I ℂ) (v : Column I) :
    Q M *ᵥ v = flow M v := by
  rw [hq M,Matrix.smul_mulVec,sum_vec,flow_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_vec,emit_apply,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul,Matrix.smul_mulVec,← Matrix.mulVec_mulVec,put_apply U hu,put_apply U hu]
  rfl

include hu hq in
theorem iterate_eq (M : Matrix I I ℂ) (k : ℕ) :
    Q M ^ k *ᵥ start I = iterate M k := by
  induction k with
  | zero => rw [pow_zero,Matrix.one_mulVec,iterate]
  | succ k ih =>
    rw [pow_succ',← Matrix.mulVec_mulVec,ih,coupling_eq U Q hu hq,iterate]

def raw (M : Matrix I I ℂ) : Column I :=
  ∑ k ∈ range (Fintype.card I + 1), (k.factorial:ℂ)⁻¹ • (Q M ^ k *ᵥ start I)

include hu hq in
theorem raw_eq (M : Matrix I I ℂ) : raw Q M = exponential M := by
  exact sum_congr rfl fun k _ => by rw [iterate_eq U Q hu hq,part]

def insertRows (left : Bool) (v : Column I) : List (I → ℂ) → Column I
  | [] => v
  | r::rs => signed (left && (rs.length % 2 == 1))
      ((∑ i, r i • U i) *ᵥ insertRows left v rs)

include hu in
theorem rows_eq (left : Bool) (v : Column I) (rs : List (I → ℂ)) :
    insertRows U left v rs = actRows left v rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih => rw [insertRows,actRows,emission_eq U hu,ih]

include hu hq in
theorem raw_input (A C : Matrix I I ℂ) (hA : Aᵀ = -A) (hC : Cᵀ = -C) (m : ℂ) :
    LaplaceInput A C m increasing (onWave (raw Q (affine A C m))) := by
  rw [raw_eq U Q hu hq]
  exact exp_input A C hA hC m

include hu hq in
theorem raw_ordered (A C : Matrix I I ℂ) (hA : Aᵀ = -A) (hC : Cᵀ = -C) (m : ℂ)
    (left : Bool) (d : ℕ) (rs : List (I → ℂ)) (xs : List I)
    (h : increasing xs) (size : xs.length = 2*d + rs.length) :
    insertRows U left (raw Q (affine A C m)) rs xs.toFinset =
      saturation (numerator left A C d rs xs) (fun j => diffs (d-j) (powers m) j) := by
  rw [rows_eq U hu,raw_eq U Q hu hq]
  exact exp_ordered A C hA hC m left d rs xs h size

theorem affine_charge (K Γ S : Matrix I I ℂ) (m : ℂ) :
    affine (majoranaCharge K Γ * halfDirac Γ S) (majoranaCharge K Γ) m =
    chargedMass K Γ S m := by
  rw [chargedMass,mul_add,Matrix.mul_smul,Matrix.mul_smul,mul_one]
  ext i j
  simp only [affine,Matrix.of_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  ring

include hu hq in
theorem raw_physical {K Γ S : Matrix I I ℂ} (sk : Kᵀ = -K)
    (g : Γᵀ * K = K * Γ) (s : Sᵀ * K = K * S) (sq : Γ * Γ = 1) (m : ℂ)
    (left : Bool) (d : ℕ) (rs : List (I → ℂ)) (xs : List I)
    (h : increasing xs) (size : xs.length = 2*d + rs.length) :
    insertRows U left (raw Q (chargedMass K Γ S m)) rs xs.toFinset =
      saturation (numerator left (majoranaCharge K Γ * halfDirac Γ S) (majoranaCharge K Γ)
        d rs xs) (fun j => diffs (d-j) (powers m) j) := by
  rw [← affine_charge]
  exact raw_ordered U Q hu hq _ _ (majoranaHalfSkew sk g s sq)
    (majoranaChargeSkew sk g) m left d rs xs h size

include hu hq in
theorem raw_orientation {Site : Type} {port : Bool} {C : Matrix I I ℂ}
    (sk : Cᵀ = -C) (point : Site → Fin 12 → I) (sites : List Site)
    (rows : ∀ x ∈ sites, ChargeRows port C (point x))
    (h : increasing (chargeSlots point sites))
    (n : ℕ) (size : sites.length = (2*n)^4)
    (full : (chargeSlots point sites).toFinset = Finset.univ) :
    raw Q C Finset.univ = 1 := by
  rw [raw_eq U Q hu hq]
  exact chargeOrientationFull (exp_vac C) (exp_spread C sk) point sites rows h n size full

#print axioms sum_vec
#print axioms emission_eq
#print axioms coupling_eq
#print axioms iterate_eq
#print axioms raw_eq
#print axioms rows_eq
#print axioms raw_input
#print axioms raw_ordered
#print axioms affine_charge
#print axioms raw_physical
#print axioms raw_orientation
end Actual1655
