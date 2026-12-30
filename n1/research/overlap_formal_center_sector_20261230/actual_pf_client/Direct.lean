import YM.CF.Fock.Laplace
import Flat
import Polynomial
import FullSlots

/-! Direct original-project consumer. No auxiliary namespace with mock objects. -/
set_option autoImplicit false
noncomputable section
open Majorana1655 YM.CF YM.CF.Fock
open scoped Matrix
namespace Actual1655
variable {I : Type} [LinearOrder I] [Fintype I]

theorem original_input (A C : Op I) (hA : Aᵀ = -A) (hC : Cᵀ = -C) (m : ℂ) :
    LaplaceInput A C m increasing (onWave (pf (affine A C m))) :=
  laplaceInput A C m _ (paired_vac _) (pf_spread _ (affine_skew A C hA hC m))

theorem original_minor (A C : Op I) (hA : Aᵀ = -A) (hC : Cᵀ = -C) (m : ℂ)
    (xs : List I) (h : increasing xs) (d : ℕ) (len : xs.length = 2*d) (w : ℂ) :
    w * pf (affine A C m) xs.toFinset =
      saturation (minor A C d xs w) (fun j => diffs (d-j) (powers m) j) :=
  laplace_saturation complexLaws _ _ _ _ _ (original_input A C hA hC m) d xs h len w

/-- Apply field insertions in their specified order to the original, undivided
pair exponential. Each leading field crosses all remaining formal odd sources
only for the convention with odd sources first. -/
def inserted (left : Bool) (M : Op I) : List (I → ℂ) → Wave I
  | [] => pairWave M
  | r::rs =>
    signed (left && (rs.length % 2 == 1))
      (acts (create (WithLp.toLp 2 r)) (inserted left M rs))

theorem prepend (r : I → ℂ) (v : Wave I) (s : Finset I) :
    (acts (create (WithLp.toLp 2 r)) v).ofLp s =
      ∑ j ∈ s, r j * (rankSign j s * v.ofLp (s.erase j)) := by
  rw [create_def,act_sum,WithLp.ofLp_sum,Finset.sum_apply]
  rw [← Finset.sum_subset s.subset_univ]
  · refine Finset.sum_congr rfl ?_
    intro j hj
    rw [act_smul,WithLp.ofLp_smul,Pi.smul_apply,put_row,if_pos hj]
    rfl
  · intro j _ hj
    rw [act_smul,WithLp.ofLp_smul,Pi.smul_apply,put_row,if_neg hj,smul_zero]

theorem insertion_coefficient (left : Bool) (M : Op I) (rs : List (I → ℂ)) (s : Finset I) :
    (inserted left M rs).ofLp s = cofactor left (pf M) rs s := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih =>
    rw [inserted,cofactor]
    have move (v : Wave I) (b : Bool) :
        (signed b v).ofLp s = signed b (v.ofLp s) := by cases b <;> rfl
    rw [move,prepend]
    exact congrArg _ (Finset.sum_congr rfl fun j _ => by rw [ih])

theorem original_ordered (A C : Op I) (hA : Aᵀ = -A) (hC : Cᵀ = -C) (m : ℂ)
    (left : Bool) (d : ℕ) (rs : List (I → ℂ)) (xs : List I)
    (h : increasing xs) (size : xs.length = 2*d + rs.length) :
    (inserted left (affine A C m) rs).ofLp xs.toFinset =
      saturation (numerator left A C d rs xs) (fun j => diffs (d-j) (powers m) j) := by
  rw [insertion_coefficient]
  exact ordered_saturation A C m _ (original_input A C hA hC m) left d rs xs h size

#print axioms original_input
#print axioms original_minor
#print axioms prepend
#print axioms insertion_coefficient
#print axioms original_ordered

/-- The row/vacuum laws uniquely determine every coordinate, including odd
subsets. The raw matrix calculation and the imported wave coincide. -/
theorem original_column (M : Op I) (sk : Mᵀ = -M) :
    pf M = exponential M :=
  wave_eq sk (paired_vac M) (pf_spread M sk)

theorem original_raw (M : Op I) : pf M = raw coupl M := by
  have vac : (vacuum I).ofLp = start I := by
    funext s
    exact basis_apply (∅ : Finset I) s
  funext s
  rw [pf,pairWave,WithLp.ofLp_sum,Finset.sum_apply,raw,Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pairTerm,WithLp.ofLp_smul,Pi.smul_apply,act_at,vac,Pi.smul_apply]

theorem original_zero (M : Op I) (sk : Mᵀ = -M) (left : Bool)
    (rs : List (I → ℂ)) (s : Finset I)
    (bad : s.card % 2 ≠ rs.length % 2 ∨ s.card < rs.length) :
    (inserted left M rs).ofLp s = 0 := by
  rw [insertion_coefficient]
  exact odd_rows sk (paired_vac M) (pf_spread M sk) left rs s bad

theorem original_physical {K Γ S : Op I} (sk : Kᵀ = -K)
    (g : Γᵀ * K = K * Γ) (s : Sᵀ * K = K * S) (sq : Γ * Γ = 1) (m : ℂ)
    (left : Bool) (d : ℕ) (rs : List (I → ℂ)) (xs : List I)
    (h : increasing xs) (size : xs.length = 2*d + rs.length)
    (full : xs.toFinset = Finset.univ) :
    (inserted left (chargedMass K Γ S m) rs).ofLp Finset.univ =
      saturation (numerator left (majoranaCharge K Γ * halfDirac Γ S) (majoranaCharge K Γ)
        d rs xs) (fun j => diffs (d-j) (powers m) j) := by
  rw [← full,← affine_charge]
  exact original_ordered _ _ (majoranaHalfSkew sk g s sq)
    (majoranaChargeSkew sk g) m left d rs xs h size

theorem original_orientation {Site : Type} {port : Bool} {C : Op I}
    (sk : Cᵀ = -C) (point : Site → Fin 12 → I) (sites : List Site)
    (rows : ∀ x ∈ sites, ChargeRows port C (point x))
    (h : increasing (chargeSlots point sites))
    (n : ℕ) (size : sites.length = (2*n)^4)
    (full : (chargeSlots point sites).toFinset = Finset.univ) :
    pf C Finset.univ = 1 :=
  chargeOrientationFull (paired_vac C) (pf_spread C sk) point sites rows h n size full

#print axioms original_column
#print axioms original_raw
#print axioms original_zero
#print axioms original_physical
#print axioms original_orientation

theorem original_conversion (M : Op I) (rs : List (I → ℂ)) (s : Finset I) :
    (inserted true M rs).ofLp s = (-1:ℂ)^(rs.length.choose 2) * (inserted false M rs).ofLp s := by
  rw [insertion_coefficient,insertion_coefficient,source_conversion]

theorem original_block (port : Bool) (n : ℕ) :
    pf (blockCharge port ((2*n)^4)) Finset.univ = 1 :=
  blockOrientationOfSpread port n (paired_vac _) (pf_spread _ (blockCharge_skew port _))

#print axioms original_conversion
#print axioms original_block
#print axioms YM.CF.Fock.paired_vac
#print axioms YM.CF.Fock.pf_spread

section Wilson
open scoped MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
variable [Nonempty I]

/-- The original antiunitary estimate transports exact Wilson symmetry
through the actual spectral projector and polarity. The transposed identity
does not require a spectral basis choice. -/
theorem original_intertwiner {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    (H : Op J) (safe : Safe H) (U : UNI J)
    (realU : chargeCC U.val = U.val) (comm : H * U.val = U.val * cc H) :
    (polarity H)ᵀ * U.val = U.val * polarity H := by
  have h := safe.antiunitary U
  rw [comm,sub_self,norm_zero,mul_zero] at h
  have eq : projector H * U.val = U.val * cc (projector H) :=
    sub_eq_zero.mp (norm_le_zero_iff.mp h)
  have self : (projector H)ᵀ = chargeCC (projector H) := by
    change (projector H)ᵀ = cc (projector H)
    rw [cc,safe.projection.isSelfAdjoint]
  have t := chargeTranspose realU self eq
  have hp : projector H + projector H = 1 + polarity H := by
    rw [projector,← add_smul,add_halves,one_smul]
  have two : (projector H + projector H)ᵀ * U.val = U.val * (projector H + projector H) := by
    rw [Matrix.transpose_add,add_mul,mul_add,t]
  rw [hp, Matrix.transpose_add,Matrix.transpose_one,add_mul,mul_add,one_mul,mul_one] at two
  exact add_left_cancel two

theorem original_wilson (H : Op I) (safe : Safe H) (U : UNI I)
    (realU : chargeCC U.val = U.val) (comm : H * U.val = U.val * cc H)
    (sk : U.valᵀ = -U.val) (Γ : Op I) (g : Γᵀ * U.val = U.val * Γ) (sq : Γ * Γ = 1)
    (m : ℂ) (left : Bool) (d : ℕ) (rs : List (I → ℂ)) (xs : List I)
    (h : increasing xs) (size : xs.length = 2*d + rs.length)
    (full : xs.toFinset = Finset.univ) :
    (inserted left (chargedMass U.val Γ (polarity H) m) rs).ofLp Finset.univ =
      saturation (numerator left (majoranaCharge U.val Γ * halfDirac Γ (polarity H))
        (majoranaCharge U.val Γ) d rs xs) (fun j => diffs (d-j) (powers m) j) :=
  original_physical sk g (original_intertwiner H safe U realU comm) sq m left d rs xs h size full

#print axioms original_intertwiner
#print axioms original_wilson
end Wilson
end Actual1655
