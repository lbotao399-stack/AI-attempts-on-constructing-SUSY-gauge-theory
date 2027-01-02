import SpectralFour.Limit

/-! Eliminate the fourth position by the undivided field identity. All contractions use the original order, including the reversed pair in the second term. -/
namespace XuGap.ChiralQuartet
noncomputable section
open scoped BigOperators

section
open Matrix ActualFiniteSU2OverlapU01
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (z : gaugeDensity β U ≠ 0)
    (lo : 2 ≤ n) (even : Even n) (hβ : 0 ≤ β)
local notation "D" => overlap U
local notation "P" => PairedCells.cell U id 0
local notation "C" => charge (n:=n)
local notation "R" => cfc (fun x : ℝ => x⁻¹) (star (overlap U) * overlap U)
local notation "L" => R * star D * star C
local notation "V" => vacuum U masslessTuning
local notation "W" => fieldWord U masslessTuning 4
local notation "p" => MassPolynomial.pf U
variable (f g h k : Slot n → ℂ)

def pairing (A B : Op n) (a b c d : Slot n → ℂ) : ℂ :=
  ((c ᵥ* A) ⬝ᵥ (d ᵥ* B)) * ((a ᵥ* A) ⬝ᵥ (b ᵥ* B)) -
  ((a ᵥ* A) ⬝ᵥ (d ᵥ* B)) * ((c ᵥ* A) ⬝ᵥ (b ᵥ* B)) -
  ((b ᵥ* A) ⬝ᵥ (d ᵥ* B)) * ((a ᵥ* A) ⬝ᵥ (c ᵥ* B))

omit [NeZero n] in
theorem scale (A B : Op n) (w : ℂ) :
    pairing A (w • B) f g h k = w^2 * pairing A B f g h k := by
  simp only [pairing,vecMul_smul,dotProduct_smul,smul_eq_mul]
  ring

include z in
theorem contract (m : ℝ) (A B : Op n) (e : B * majoranaMatrix U m = A) :
    fieldWord U m 4 ![f ᵥ* A,g ᵥ* A,h ᵥ* A,k ᵥ* A] =
      pairing A B f g h k * vacuum U m := by
  have two (a b : Slot n → ℂ) :
      fieldWord U m 2 ![a ᵥ* A,b ᵥ* A] = ((a ᵥ* A) ⬝ᵥ (b ᵥ* B)) * vacuum U m := by
    have y := TwoCofactor.cofactor β U z m (a ᵥ* A) (b ᵥ* B)
    rwa [vecMul_vecMul,e] at y
  have t := OriginalMeasure.field_contact β m U z ![f ᵥ* A,g ᵥ* A] (h ᵥ* A) (k ᵥ* B)
  have u (a b c d : Slot n → ℂ) : OriginalMeasure.extendTest ![a,b] c d = ![a,b,c,d] := by
    funext i
    fin_cases i <;> rfl
  have u0 (a b c : Slot n → ℂ) : Function.update ![a,b] 0 c = ![c,b] := by
    funext i
    fin_cases i <;> rfl
  have u1 (a b c : Slot n → ℂ) : Function.update ![a,b] 1 c = ![a,c] := by
    funext i
    fin_cases i <;> rfl
  rw [vecMul_vecMul,e,u,Fin.sum_univ_two,u0,u1,two,two,two] at t
  rw [t,pairing]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,dotProduct_comm (k ᵥ* B)]
  ring

end

/-! An affine change of external rows solves the massive equation up to the scalar mass. It reduces to the identity on the rows at mass zero. -/
section
open Matrix ActualFiniteSU2OverlapU01
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (z : gaugeDensity β U ≠ 0)
    (lo : 2 ≤ n) (even : Even n) (hβ : 0 ≤ β)
local notation "D" => overlap U
local notation "P" => PairedCells.cell U id 0
local notation "C" => charge (n:=n)
local notation "R" => cfc (fun x : ℝ => x⁻¹) (star (overlap U) * overlap U)
local notation "L" => R * star D * star C
local notation "V" => vacuum U masslessTuning
local notation "W" => fieldWord U masslessTuning 4
local notation "p" => MassPolynomial.pf U
variable (f g h k : Slot n → ℂ)
open Filter Topology
open Polynomial (X)
open KernelOrder (nullity)
local notation "T" => fun (m : ℝ) => (1 : Op n) +
    (m:ℂ) • (R * star D - (1-P))
local notation "B" => fun (m : ℝ) => P * star C + (m:ℂ) • L

include z in
theorem pencil (m : ℝ) : B m * majoranaMatrix U m = (m:ℂ) • T m := by
  have e : R * star D * D = 1-P := by rw [mul_assoc,TwoCofactor.inverse]
  have y : P * D = 0 := (PairedCells.commute β U id 0 z).eq.trans (KernelOrder.kill U)
  have b : B m * C = P + (m:ℂ) • (R * star D) := by
    rw [add_mul,Matrix.smul_mul,mul_assoc,mul_assoc (R * star D),
      PowerTrace.charge_unitary,mul_one,mul_one]
  rw [majoranaMatrix,← mul_assoc,b,massive,mul_add,Matrix.mul_smul,Matrix.mul_smul,
    mul_one,add_mul,Matrix.smul_mul,e,y,Complex.ofReal_sub,Complex.ofReal_one]
  module

include z in
theorem formula (m : ℝ) (hm : m ≠ 0) (q : ℝ)
    (hq : (p).eval m = m^2 * q) :
    fieldWord U m 4 ![f ᵥ* T m,g ᵥ* T m,h ᵥ* T m,k ᵥ* T m] =
      pairing (T m) (B m) f g h k * (q:ℂ) := by
  have a : (m:ℂ) ≠ 0 := by exact_mod_cast hm
  have eq : (m:ℂ)⁻¹ • B m * majoranaMatrix U m = T m := by
    rw [Matrix.smul_mul,pencil β U z,inv_smul_smul₀ a]
  have v : vacuum U m = (m:ℂ)^2 * (q:ℂ) := by
    rw [MassPair.real β U z m]
    change ((vacuum U m).re:ℂ) = _
    rw [← MassPolynomial.value,hq,Complex.ofReal_mul,Complex.ofReal_pow]
  rw [contract β U z f g h k m _ _ eq,scale,v]
  field_simp

include z lo even hβ in
theorem second (d : nullity U ≠ 0) :
    ∃ q : Polynomial ℝ, p = X^2*q ∧ q.eval 0 = (p).coeff 2 := by
  have ge := AdjointIndex.singular β U z lo even hβ d
  have e := KernelOrder.twice β U z lo even
  have u : X^2 ∣ p := Polynomial.X_pow_dvd_iff.mpr fun j hj =>
    KernelOrder.earlier U j (by omega)
  obtain ⟨q,hq⟩ := u
  exact ⟨q,hq,by rw [hq,Polynomial.coeff_X_pow_mul',if_pos (by decide),Nat.sub_self,
    Polynomial.coeff_zero_eq_eval_zero]⟩

end

/-! On a singular field the ordered four-row word is the second mass coefficient times the alternating contractions of the kernel projection. This argument takes the limit on a single field. -/
section
open Matrix ActualFiniteSU2OverlapU01
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (z : gaugeDensity β U ≠ 0)
    (lo : 2 ≤ n) (even : Even n) (hβ : 0 ≤ β)
local notation "D" => overlap U
local notation "P" => PairedCells.cell U id 0
local notation "C" => charge (n:=n)
local notation "R" => cfc (fun x : ℝ => x⁻¹) (star (overlap U) * overlap U)
local notation "L" => R * star D * star C
local notation "V" => vacuum U masslessTuning
local notation "W" => fieldWord U masslessTuning 4
local notation "p" => MassPolynomial.pf U
variable (f g h k : Slot n → ℂ)
open Filter Topology
open Polynomial (X)
open KernelOrder (nullity)
local notation "T" => fun (m : ℝ) => (1 : Op n) +
    (m:ℂ) • (R * star D - (1-P))
local notation "B" => fun (m : ℝ) => P * star C + (m:ℂ) • L

omit [NeZero n] in
theorem continuous_pairing (A J : ℝ → Op n) (a : Continuous A) (b : Continuous J) :
    Continuous (fun m => pairing (A m) (J m) f g h k) := by
  have e (u v : Slot n → ℂ) :
      Continuous (fun m => (u ᵥ* A m) ⬝ᵥ (v ᵥ* J m)) := by
    unfold vecMul dotProduct
    fun_prop
  exact ((e h k).mul (e f g) |>.sub ((e f k).mul (e h g))).sub ((e g k).mul (e f h))

theorem continuous_rows (A : ℝ → Op n) (a : Continuous A) :
    Continuous (fun m => fieldWord U m 4 ![f ᵥ* A m,g ᵥ* A m,h ᵥ* A m,k ᵥ* A m]) := by
  unfold fieldWord
  apply MeasurableMaximum.continuous_word
  · intro i j
    unfold orderedMatrix majoranaMatrix massive
    simp only [Matrix.mul_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    fun_prop
  intro i j
  have e (u : Slot n → ℂ) (l : Slot n) : Continuous (fun m => (u ᵥ* A m) l) := by
    unfold vecMul dotProduct
    fun_prop
  fin_cases i
  · exact e f _
  · exact e g _
  · exact e h _
  · exact e k _

include z lo even hβ in
theorem singular (d : nullity U ≠ 0) :
    W ![f,g,h,k] = pairing 1 (P * star C) f g h k * ((p).coeff 2:ℂ) := by
  obtain ⟨q,hq,zero⟩ := second β U z lo even hβ d
  have t : Continuous T := by fun_prop
  have b : Continuous B := by fun_prop
  have eq : (fun m => fieldWord U m 4 ![f ᵥ* T m,g ᵥ* T m,h ᵥ* T m,k ᵥ* T m]) =ᶠ[𝓝[>] (0:ℝ)]
      (fun m => pairing (T m) (B m) f g h k * ((q.eval m:ℝ):ℂ)) := by
    filter_upwards [self_mem_nhdsWithin] with m hm
    exact formula β U z f g h k m (ne_of_gt hm) _ (by
      rw [hq,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X])
  have i := (continuous_rows U f g h k T t).continuousWithinAt
    (s:=Set.Ioi (0:ℝ)) (x:=0)
  have j := ((continuous_pairing f g h k T B t b).mul
    (Complex.continuous_ofReal.comp q.continuous)).continuousWithinAt
    (s:=Set.Ioi (0:ℝ)) (x:=0)
  have y := tendsto_nhds_unique (i.tendsto.congr' eq) j.tendsto
  simpa only [Pi.mul_apply,Function.comp_apply,zero,Complex.ofReal_zero,zero_smul,add_zero,vecMul_one,
    masslessTuning] using y

end

end
end XuGap.ChiralQuartet
#print axioms XuGap.ChiralQuartet.pairing
#print axioms XuGap.ChiralQuartet.scale
#print axioms XuGap.ChiralQuartet.contract
#print axioms XuGap.ChiralQuartet.pencil
#print axioms XuGap.ChiralQuartet.formula
#print axioms XuGap.ChiralQuartet.second
#print axioms XuGap.ChiralQuartet.continuous_pairing
#print axioms XuGap.ChiralQuartet.continuous_rows
#print axioms XuGap.ChiralQuartet.singular
