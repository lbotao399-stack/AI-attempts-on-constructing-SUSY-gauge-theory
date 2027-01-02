import n1.research.u07_literal_observer_mass_20270102.ActualMassRow
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

/-!
The literal finite marked observable used by MovingObserver.MovingTrace:
one physical matrix, one site/spin/color row, one original mass and sea.
The admitted circle/normal/invertibility and finite source identity in the
explicit premises below are the original independently checked U01/U02
lemmas, not multiscale or fitted-history assumptions. The module does not
prove the missing all-depth analytic tilt bound.
-/
noncomputable section
open scoped Matrix BigOperators
open Finset
namespace U07ActualTiltSource
open XuGap.ActualFiniteSU2OverlapU01

variable {n : ℕ} [NeZero n]

def centeredActual (U : Config n) (m : ℝ) : Op n :=
  (1-overlap U) * (massive U m)⁻¹

def literalRowSize (v : Slot n → ℂ) : ℝ := Real.sqrt (∑ i, ‖v i‖^2)

def literalMarked (U : Config n) (m : ℝ) (Z : Site n → ℝ) (i : Slot n) : ℝ :=
  Z i.1 * literalRowSize (Pi.single i 1 ᵥ* centeredActual U m)^2

theorem massive_inverse_sides (U : Config n) (m : ℝ)
    (hu : IsUnit (massive U m)) :
    (massive U m)⁻¹ * massive U m = 1 ∧
      massive U m * (massive U m)⁻¹ = 1 :=
  ⟨Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),
   Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)⟩

theorem centered_right (U : Config n) (m : ℝ) (hu : IsUnit (massive U m)) :
    massive U m * centeredActual U m = 1-overlap U := by
  have h : massive U m * (1-overlap U) = (1-overlap U) * massive U m := by
    rw [mul_sub,sub_mul,mul_one,one_mul]
    unfold massive
    simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
  rw [centeredActual,← mul_assoc,h,mul_assoc,(massive_inverse_sides U m hu).2,mul_one]

/-- The actual finite row inverse is accretive, using the original admitted
half-overlap circle and normality, and only the positive-mass inverse. -/
theorem centered_positive (U : Config n) (m : ℝ)
    (hu : IsUnit (massive U m))
    (hn : star (overlap U) * overlap U = overlap U * star (overlap U))
    (hc : star (overlap U) * overlap U =
       (1/2:ℂ) • (overlap U + star (overlap U))) :
    centeredActual U m + star (centeredActual U m) =
      ((2*m:ℝ):ℂ) • (centeredActual U m * star (centeredActual U m)) := by
  let A := massive U m
  let K := centeredActual U m
  let S := 1-overlap U
  have h1 : A * K = S := centered_right U m hu
  have h2 : star K * star A = star S := by rw [← star_mul,h1]
  have h3 : S * star A + A * star S = ((2*m:ℝ):ℂ) • (S * star S) := by
    have e : A = overlap U + (m:ℂ) • S := by
      unfold A S massive
      push_cast
      module
    have t : S * star (overlap U) + overlap U * star S = 0 := by
      rw [show S = 1-overlap U from rfl,star_sub,star_one,sub_mul,mul_sub,one_mul,mul_one]
      simp only [← hn,hc]
      module
    rw [e,star_add,star_smul,show star (m:ℂ)=(m:ℂ) by simp,mul_add,
      mul_smul_comm,add_mul,smul_mul_assoc,add_add_add_comm,t,zero_add]
    push_cast
    module
  have h4 : A * (K + star K) * star A =
      A * (((2*m:ℝ):ℂ) • (K * star K)) * star A := by
    rw [mul_add,h1,add_mul,mul_assoc A (star K),h2,h3,mul_smul_comm,
      smul_mul_assoc,← mul_assoc A K,h1,mul_assoc,h2]
  have hi : A⁻¹ * A = 1 := (massive_inverse_sides U m hu).1
  have ht : star A * star A⁻¹ = 1 := by rw [← star_mul,hi,star_one]
  have g := congrArg (fun X => A⁻¹ * X * star A⁻¹) h4
  simp only [← mul_assoc,hi,one_mul] at g
  simpa only [mul_assoc,ht,mul_one] using g

theorem actual_inverse_split (U : Config n) (m : ℝ)
    (hu : IsUnit (massive U m)) :
    (massive U m)⁻¹ = 1 + ((1-m:ℝ):ℂ) • centeredActual U m := by
  have ht : 1 - massive U m = ((1-m:ℝ):ℂ) • (1-overlap U) := by
    unfold massive
    push_cast
    module
  calc
    _ = massive U m * (massive U m)⁻¹ +
      (1 - massive U m) * (massive U m)⁻¹ := by
        rw [sub_mul,one_mul]
        abel
    _ = _ := by
      rw [(massive_inverse_sides U m hu).2,ht,smul_mul_assoc]
      rfl

omit [NeZero n] in
theorem size_square (x : Slot n → ℂ) :
    ((literalRowSize x ^ 2 : ℝ) : ℂ) = x ⬝ᵥ star x := by
  rw [literalRowSize,Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),Complex.ofReal_sum]
  unfold dotProduct
  exact sum_congr rfl fun i _ => by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    rfl

omit [NeZero n] in
theorem size_matrix (x : Slot n → ℂ) (A : Op n) :
    ((literalRowSize (x ᵥ* A) ^ 2 : ℝ) : ℂ) =
      (x ᵥ* (A * star A)) ⬝ᵥ star x := by
  rw [size_square,Matrix.star_vecMul,Matrix.dotProduct_mulVec,Matrix.vecMul_vecMul]
  rfl

omit [NeZero n] in
theorem vecMul_scalar (a : ℂ) (x : Slot n → ℂ) (A : Op n) :
    x ᵥ* (a • A) = a • (x ᵥ* A) := by
  ext i
  simp only [Matrix.vecMul, dotProduct,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem centered_reading (U : Config n) (m : ℝ)
    (hu : IsUnit (massive U m))
    (hn : star (overlap U) * overlap U = overlap U * star (overlap U))
    (hc : star (overlap U) * overlap U =
       (1/2:ℂ) • (overlap U + star (overlap U))) (v : Slot n → ℂ) :
    (((v ᵥ* centeredActual U m) ⬝ᵥ star v)).re =
      m * literalRowSize (v ᵥ* centeredActual U m)^2 := by
  let K := centeredActual U m
  have h : star ((v ᵥ* K) ⬝ᵥ star v) = (v ᵥ* star K) ⬝ᵥ star v := by
    rw [← Matrix.star_dotProduct_star,star_star,Matrix.star_vecMul,Matrix.dotProduct_mulVec]
    rfl
  have e := congrArg (fun A => (v ᵥ* A) ⬝ᵥ star v)
    (centered_positive U m hu hn hc)
  rw [Matrix.vecMul_add,add_dotProduct,← h,vecMul_scalar,smul_dotProduct,smul_eq_mul,
    ← size_matrix] at e
  have g := congrArg Complex.re e
  simp only [Complex.add_re,Complex.star_def,Complex.conj_re,Complex.re_ofReal_mul,
    Complex.ofReal_re] at g
  unfold K at g
  linarith

/-- Definitionally the literal MovingTrace.marked observable, rewritten as
the actual centered fixed-row Green reading without a local Pfaffian divide. -/
theorem marked_centered_reading (U : Config n) (m : ℝ) (Z : Site n → ℝ)
    (hu : IsUnit (massive U m))
    (hn : star (overlap U) * overlap U = overlap U * star (overlap U))
    (hc : star (overlap U) * overlap U =
       (1/2:ℂ) • (overlap U + star (overlap U))) (i : Slot n) :
    m * literalMarked U m Z i =
      Z i.1 * (((Pi.single i 1 ᵥ* centeredActual U m) ⬝ᵥ star (Pi.single i 1))).re := by
  rw [centered_reading U m hu hn hc]
  unfold literalMarked
  ring

def markedRawRows (i : Slot n) : Fin 2 → Slot n → ℂ :=
  fun j => if j=0 then charge *ᵥ Pi.single i 1 else Pi.single i 1

/-- Exact k=0 instance of the original native raw Wick step, contracted
with the actual charge column. The raw-step premise is written in its
original matrix form rather than assuming the final centered reading. -/
theorem marked_raw_source_matching (U : Config n) (m : ℝ) (i : Slot n)
    (hcharge : (-charge : Op n) * charge = 1)
    (hraw : fieldWord U m 2 (markedRawRows i) =
      ((Pi.single i 1 ᵥ* ((massive U m)⁻¹ * (-charge))) ⬝ᵥ
        (charge *ᵥ Pi.single i 1)) * vacuum U m) :
    fieldWord U m 2 (markedRawRows i) =
      ((Pi.single i 1 ᵥ* (massive U m)⁻¹) ⬝ᵥ
        star (Pi.single i 1)) * vacuum U m := by
  have hs : star (Pi.single i (1:ℂ) : Slot n → ℂ) = Pi.single i 1 := by
    ext j
    by_cases h : j=i <;> simp [h]
  rw [hraw,hs,Matrix.dotProduct_mulVec,Matrix.vecMul_vecMul,mul_assoc,
    hcharge,mul_one]

/-- The raw ordered two-source coefficient with the exact original
site-slot unit contact removed. The source hypothesis is precisely
SeaRecursion.raw_step at k=0 (first charge column, second basis row)
using charge_inverse = (-charge)*charge=1. No abstract coefficient is used. -/
theorem marked_undivided_reading (U : Config n) (m : ℝ) (Z : Site n → ℝ)
    (hu : IsUnit (massive U m))
    (hn : star (overlap U) * overlap U = overlap U * star (overlap U))
    (hc : star (overlap U) * overlap U =
       (1/2:ℂ) • (overlap U + star (overlap U))) (i : Slot n)
    (hv : (vacuum U m).im = 0)
    (hsource : fieldWord U m 2 (markedRawRows i) =
      (((Pi.single i 1 ᵥ* (massive U m)⁻¹) ⬝ᵥ star (Pi.single i 1))) * vacuum U m) :
    m * (1-m) * (vacuum U m).re * literalMarked U m Z i =
      Z i.1 * (fieldWord U m 2 (markedRawRows i) - vacuum U m).re := by
  have he : ((Pi.single i 1 : Slot n → ℂ) ⬝ᵥ star (Pi.single i 1)) = 1 := by
    simp [dotProduct,Pi.single_apply]
  have hs : ((Pi.single i 1 ᵥ* (massive U m)⁻¹) ⬝ᵥ star (Pi.single i 1)) =
      1 + ((1-m:ℝ):ℂ) *
        ((Pi.single i 1 ᵥ* centeredActual U m) ⬝ᵥ star (Pi.single i 1)) := by
    rw [actual_inverse_split U m hu,Matrix.vecMul_add,Matrix.vecMul_one,
      vecMul_scalar,add_dotProduct,smul_dotProduct,smul_eq_mul,he]
  have hre (q : ℂ) : ((((1-m:ℝ):ℂ) * q) * vacuum U m).re =
      (1-m) * q.re * (vacuum U m).re := by
    rw [Complex.mul_re,hv,mul_zero,sub_zero,Complex.re_ofReal_mul]
  rw [hsource,hs,add_mul,one_mul,add_sub_cancel_left,hre,
    centered_reading U m hu hn hc]
  unfold literalMarked
  ring

/- Literal charge columns of each original pair. -/
omit [NeZero n] in
theorem charge_column_zero (o : Site n) (c : Fin 3) :
    charge *ᵥ (Pi.single (o,(0:Fin 4),c) 1 : Slot n → ℂ) =
      Pi.single (o,(1:Fin 4),c) 1 := by
  classical
  ext j
  rcases j with ⟨x,t,d⟩
  rw [Matrix.mulVec_single_one]
  have hspin := U07ActualMassRow.chargeSpin_entries
  by_cases hx : x=o <;> by_cases hd : d=c <;>
    fin_cases t <;> simp_all [charge,liftSpin]

omit [NeZero n] in
theorem charge_column_one (o : Site n) (c : Fin 3) :
    charge *ᵥ (Pi.single (o,(1:Fin 4),c) 1 : Slot n → ℂ) =
      -Pi.single (o,(0:Fin 4),c) 1 := by
  classical
  ext j
  rcases j with ⟨x,t,d⟩
  rw [Matrix.mulVec_single_one]
  have hspin := U07ActualMassRow.chargeSpin_entries
  by_cases hx : x=o <;> by_cases hd : d=c <;>
    fin_cases t <;> simp_all [charge,liftSpin]

omit [NeZero n] in
theorem charge_column_two (o : Site n) (c : Fin 3) :
    charge *ᵥ (Pi.single (o,(2:Fin 4),c) 1 : Slot n → ℂ) =
      -Pi.single (o,(3:Fin 4),c) 1 := by
  classical
  ext j
  rcases j with ⟨x,t,d⟩
  rw [Matrix.mulVec_single_one]
  have hspin := U07ActualMassRow.chargeSpin_entries
  by_cases hx : x=o <;> by_cases hd : d=c <;>
    fin_cases t <;> simp_all [charge,liftSpin]

omit [NeZero n] in
theorem charge_column_three (o : Site n) (c : Fin 3) :
    charge *ᵥ (Pi.single (o,(3:Fin 4),c) 1 : Slot n → ℂ) =
      Pi.single (o,(2:Fin 4),c) 1 := by
  classical
  ext j
  rcases j with ⟨x,t,d⟩
  rw [Matrix.mulVec_single_one]
  have hspin := U07ActualMassRow.chargeSpin_entries
  by_cases hx : x=o <;> by_cases hd : d=c <;>
    fin_cases t <;> simp_all [charge,liftSpin]

omit [NeZero n] in
theorem actual_charge_inverse : (-charge : Op n) * charge = 1 := by
  classical
  have he (o : Site n) (t : Fin 4) (c : Fin 3) :
      ((-charge : Op n) * charge) *ᵥ Pi.single (o,t,c) 1 =
        Pi.single (o,t,c) 1 := by
    rw [← Matrix.mulVec_mulVec]
    have ht : ∀ j : Fin 4, j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by decide
    rcases ht t with rfl | rfl | rfl | rfl
    · rw [charge_column_zero,Matrix.neg_mulVec,charge_column_one,neg_neg]
    · rw [charge_column_one,Matrix.mulVec_neg,Matrix.neg_mulVec,charge_column_zero,neg_neg]
    · rw [charge_column_two,Matrix.mulVec_neg,Matrix.neg_mulVec,charge_column_three,neg_neg]
    · rw [charge_column_three,Matrix.neg_mulVec,charge_column_two,neg_neg]
  ext i j
  rcases j with ⟨o,t,c⟩
  have h := congrArg (fun v : Slot n → ℂ => v i) (he o t c)
  simpa [Matrix.mulVec_single_one,Matrix.one_apply,Pi.single_apply,eq_comm] using h

omit [NeZero n] in
theorem actual_charge_skew : (charge (n:=n))ᵀ = -charge := by
  classical
  ext i j
  rcases i with ⟨x,s,c⟩
  rcases j with ⟨y,t,d⟩
  have hspin := U07ActualMassRow.chargeSpin_entries
  by_cases hx : x=y <;> by_cases hd : c=d <;>
    fin_cases s <;> fin_cases t <;>
    simp_all [charge,liftSpin,eq_comm]

omit [NeZero n] in
theorem actual_negative_charge_skew : (-charge : Op n)ᵀ = -(-charge) := by
  rw [Matrix.transpose_neg,actual_charge_skew]

/- The original centered source coefficient is alternating multilinear
on two rows. These are exactly the source-order signs of Sites §1:
e_i followed by its charge column reads the same signed pair on either
partner, before the positive-source normalization. -/
omit [NeZero n] in
theorem marked_pair_partner (o : Site n) (c : Fin 3)
    (W : (Slot n → ℂ) → (Slot n → ℂ) → ℂ)
    (hskew : ∀ f g, W f g = -W g f)
    (hneg : ∀ f g, W f (-g) = - W f g) :
    let e : Fin 4 → Slot n → ℂ := fun i => Pi.single (o,i,c) 1
    W (e 0) (charge *ᵥ e 0) = W (e 0) (e 1) ∧
    W (e 1) (charge *ᵥ e 1) = W (e 0) (e 1) ∧
    W (e 2) (charge *ᵥ e 2) = -W (e 2) (e 3) ∧
    W (e 3) (charge *ᵥ e 3) = -W (e 2) (e 3) := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · rw [charge_column_zero]
  · rw [charge_column_one,hneg,
      hskew (Pi.single (o,(1:Fin 4),c) 1) (Pi.single (o,(0:Fin 4),c) 1),neg_neg]
  · rw [charge_column_two,hneg]
  · rw [charge_column_three,
      hskew (Pi.single (o,(3:Fin 4),c) 1) (Pi.single (o,(2:Fin 4),c) 1)]

/-- The literal unscaled normalized two-source matrix of Source(3). -/
def centeredBilinear (U : Config n) (m : ℝ) (v u : Slot n → ℂ) : ℂ :=
  (v ᵥ* (centeredActual U m * (-charge))) ⬝ᵥ u

theorem centeredBilinear_neg (U : Config n) (m : ℝ) (v u : Slot n → ℂ) :
    centeredBilinear U m v (-u) = -centeredBilinear U m v u := by
  unfold centeredBilinear
  rw [dotProduct_neg]

theorem centeredBilinear_charge (U : Config n) (m : ℝ)
    (hcharge : (-charge : Op n) * charge = 1) (v : Slot n → ℂ) :
    centeredBilinear U m v (charge *ᵥ v) =
      (v ᵥ* centeredActual U m) ⬝ᵥ v := by
  unfold centeredBilinear
  rw [Matrix.dotProduct_mulVec,Matrix.vecMul_vecMul,mul_assoc,hcharge,mul_one]

/-- Actual ordered covariance antisymmetry from the literal skew Majorana
matrix and the positive massive inverse, as in original SeaEnergy.raw_skew. -/
theorem actual_rawPair_skew (U : Config n) (m : ℝ)
    (hu : IsUnit (massive U m))
    (hs : (majoranaMatrix U m)ᵀ = -majoranaMatrix U m)
    (v u : Slot n → ℂ) :
    (v ᵥ* ((massive U m)⁻¹ * (-charge))) ⬝ᵥ u =
      -((u ᵥ* ((massive U m)⁻¹ * (-charge))) ⬝ᵥ v) := by
  let A := majoranaMatrix U m
  let Q := (massive U m)⁻¹ * (-charge)
  have h : Q * A = 1 := by
    unfold Q A majoranaMatrix
    rw [← mul_assoc,mul_assoc (massive U m)⁻¹,actual_charge_inverse,mul_one]
    exact (massive_inverse_sides U m hu).1
  have hi : A * Qᵀ = -1 := by
    have e := congrArg Matrix.transpose h
    rw [Matrix.transpose_mul,show Aᵀ = -A from hs,neg_mul,Matrix.transpose_one,neg_eq_iff_eq_neg] at e
    exact e
  have ht : Qᵀ = -Q := by
    calc
      _ = Q * A * Qᵀ := by rw [h,one_mul]
      _ = _ := by rw [mul_assoc,hi,mul_neg,mul_one]
  change (v ᵥ* Q) ⬝ᵥ u = -((u ᵥ* Q) ⬝ᵥ v)
  rw [← Matrix.mulVec_transpose,dotProduct_comm,Matrix.dotProduct_mulVec,ht,
    Matrix.vecMul_neg,neg_dotProduct]

theorem centeredBilinear_skew (U : Config n) (m : ℝ)
    (hu : IsUnit (massive U m)) (hm : m ≠ 1)
    (ht : (-charge : Op n)ᵀ = -(-charge))
    (hraw : ∀ v u : Slot n → ℂ,
      (v ᵥ* ((massive U m)⁻¹ * (-charge))) ⬝ᵥ u =
        -((u ᵥ* ((massive U m)⁻¹ * (-charge))) ⬝ᵥ v))
    (v u : Slot n → ℂ) :
    centeredBilinear U m v u = -centeredBilinear U m u v := by
  have hs (a b : Slot n → ℂ) :
      (a ᵥ* ((massive U m)⁻¹ * (-charge))) ⬝ᵥ b =
        (a ᵥ* (-charge)) ⬝ᵥ b +
          ((1-m:ℝ):ℂ) * centeredBilinear U m a b := by
    rw [actual_inverse_split U m hu,add_mul,one_mul,smul_mul_assoc,
      Matrix.vecMul_add,vecMul_scalar,add_dotProduct,smul_dotProduct,smul_eq_mul]
    rfl
  have hunit : (v ᵥ* (-charge)) ⬝ᵥ u = -((u ᵥ* (-charge)) ⬝ᵥ v) := by
    rw [← Matrix.mulVec_transpose,dotProduct_comm,Matrix.dotProduct_mulVec,ht,
      Matrix.vecMul_neg,neg_dotProduct]
  have e := hraw v u
  rw [hs,hs,hunit] at e
  have hz : ((1-m:ℝ):ℂ) ≠ 0 := by
    exact_mod_cast sub_ne_zero.mpr (Ne.symm hm)
  apply (mul_left_cancel₀ hz)
  linear_combination e

theorem marked_exact_centeredBilinear (U : Config n) (m : ℝ) (Z : Site n → ℝ)
    (hu : IsUnit (massive U m))
    (hn : star (overlap U) * overlap U = overlap U * star (overlap U))
    (hc : star (overlap U) * overlap U =
       (1/2:ℂ) • (overlap U + star (overlap U)))
    (hcharge : (-charge : Op n) * charge = 1) (i : Slot n) :
    m * literalMarked U m Z i =
      Z i.1 * (centeredBilinear U m (Pi.single i 1) (charge *ᵥ Pi.single i 1)).re := by
  have hs : star (Pi.single i (1:ℂ) : Slot n → ℂ) = Pi.single i 1 := by
    ext j
    by_cases h : j=i <;> simp [h]
  rw [marked_centered_reading U m Z hu hn hc,hs,centeredBilinear_charge U m hcharge]

/-- On the actual admitted massive source, both partners have the same
weighted marked moment before integrating gauge, so the analytic singlet
bound controls all four microscopic spin rows. -/
theorem marked_partner_equal (U : Config n) (m : ℝ) (Z : Site n → ℝ)
    (hu : IsUnit (massive U m)) (hm : 0 < m) (hm1 : m < 1)
    (hn : star (overlap U) * overlap U = overlap U * star (overlap U))
    (hc : star (overlap U) * overlap U =
       (1/2:ℂ) • (overlap U + star (overlap U)))
    (hmajor : (majoranaMatrix U m)ᵀ = -majoranaMatrix U m)
    (o : Site n) (c : Fin 3) :
    literalMarked U m Z (o,(0:Fin 4),c) = literalMarked U m Z (o,(1:Fin 4),c) ∧
    literalMarked U m Z (o,(2:Fin 4),c) = literalMarked U m Z (o,(3:Fin 4),c) := by
  have hp := marked_pair_partner o c (centeredBilinear U m)
    (centeredBilinear_skew U m hu hm1.ne actual_negative_charge_skew
      (actual_rawPair_skew U m hu hmajor))
    (centeredBilinear_neg U m)
  dsimp only at hp
  constructor
  · apply mul_left_cancel₀ hm.ne'
    rw [marked_exact_centeredBilinear U m Z hu hn hc actual_charge_inverse,
      marked_exact_centeredBilinear U m Z hu hn hc actual_charge_inverse,hp.1,hp.2.1]
  · apply mul_left_cancel₀ hm.ne'
    rw [marked_exact_centeredBilinear U m Z hu hn hc actual_charge_inverse,
      marked_exact_centeredBilinear U m Z hu hn hc actual_charge_inverse,hp.2.2.1,hp.2.2.2]

#print axioms U07ActualTiltSource.centered_positive
#print axioms U07ActualTiltSource.actual_inverse_split
#print axioms U07ActualTiltSource.marked_centered_reading
#print axioms U07ActualTiltSource.marked_raw_source_matching
#print axioms U07ActualTiltSource.marked_undivided_reading
#print axioms U07ActualTiltSource.charge_column_zero
#print axioms U07ActualTiltSource.charge_column_one
#print axioms U07ActualTiltSource.charge_column_two
#print axioms U07ActualTiltSource.charge_column_three
#print axioms U07ActualTiltSource.actual_charge_inverse
#print axioms U07ActualTiltSource.actual_charge_skew
#print axioms U07ActualTiltSource.marked_pair_partner
#print axioms U07ActualTiltSource.actual_rawPair_skew
#print axioms U07ActualTiltSource.marked_partner_equal

end U07ActualTiltSource
