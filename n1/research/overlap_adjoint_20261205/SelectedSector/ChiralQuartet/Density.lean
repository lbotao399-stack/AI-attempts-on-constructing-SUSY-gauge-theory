import ChiralQuartet.Weyl

/-! For the plus bilinear the charge orientation gives spin one before spin zero, at each site and color. Each coordinate row has positive chirality. -/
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
open scoped ComplexConjugate
open WeylMaximum (weyl)
open ActualU2GWAlgebra ActualU2AdmittedSkew
local notation "J" => Site n × Fin 3
variable (i j : Site n × Fin 3)

def slot {l : ℕ} (x : Site l × Fin 3) (r : Fin 4) : Slot l := (x.1,r,x.2)

def unitRow {l : ℕ} (x : Site l × Fin 3) (r : Fin 4) : Slot l → ℂ :=
  Pi.single (slot x r) 1

section
omit [NeZero n]

theorem read (r : Fin 4) (x : Slot n → ℂ) : unitRow i r ⬝ᵥ x = x (slot i r) := by
  rw [unitRow,single_dotProduct,one_mul]

theorem extract (r s : Fin 4) (A : Op n) :
    unitRow i r ⬝ᵥ (unitRow j s ᵥ* A) = A (slot j s) (slot i r) := by
  rw [read,unitRow,single_vecMul,one_smul]
  rfl

theorem positive (r : Fin 4) (a : r = 0 ∨ r = 1) :
    unitRow i r ᵥ* weyl n 0 = unitRow i r := by
  apply (WeylMaximum.plus _).mpr
  rw [unitRow,single_vecMul,one_smul]
  funext ⟨y,s,l⟩
  rcases a with rfl | rfl <;> fin_cases s <;>
    simp [row,chir,liftSpin,gradingSpin,slot,Pi.single_apply,eq_comm]

theorem first : C *ᵥ unitRow i 0 = unitRow i 1 := by
  rw [unitRow,mulVec_single]
  funext ⟨y,s,l⟩
  fin_cases s <;> simp [col,charge,liftSpin,OriginalMeasure.charge_entries,slot,unitRow,Pi.single_apply]

theorem next : C *ᵥ unitRow i 1 = -unitRow i 0 := by
  rw [unitRow,mulVec_single]
  funext ⟨y,s,l⟩
  fin_cases s <;> simp [col,charge,liftSpin,OriginalMeasure.charge_entries,slot,unitRow,Pi.single_apply]
  split <;> simp

end

theorem adjoint : star C = -C := by
  have u := congrArg (fun A : Op n => A * star C) (OriginalMeasure.charge_inverse (n:=n))
  rwa [one_mul,mul_assoc,mul_eq_one_comm.mp PowerTrace.charge_unitary,mul_one,eq_comm] at u

theorem top (x : Slot n → ℂ) :
    unitRow i 1 ⬝ᵥ (x ᵥ* star C) = x (slot i 0) := by
  rw [dotProduct_comm,← dotProduct_mulVec,adjoint,neg_mulVec,next,neg_neg,unitRow,
    dotProduct_single,mul_one]

theorem bottom (x : Slot n → ℂ) :
    unitRow i 0 ⬝ᵥ (x ᵥ* star C) = -x (slot i 1) := by
  rw [dotProduct_comm,← dotProduct_mulVec,adjoint,neg_mulVec,first,dotProduct_neg,unitRow,
    dotProduct_single,mul_one]

end

/-! The null-space projector is Hermitian and self-dual. Its two positive spin components give conjugate diagonal blocks and an antisymmetric off-diagonal block. -/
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
open scoped ComplexConjugate
open WeylMaximum (weyl)
open ActualU2GWAlgebra ActualU2AdmittedSkew
local notation "J" => Site n × Fin 3
variable (i j : Site n × Fin 3)
local notation "A" => P * star C
local notation "u" => unitRow
local notation "s" => slot

omit [NeZero n] in
theorem coord (M : Op n) (r t : Fin 4) :
    (u i r ᵥ* M) (s j t) = M (s i r) (s j t) := by
  rw [unitRow,single_vecMul,one_smul]
  rfl

theorem upper (M : Op n) (r : Fin 4) :
    (M * star C) (s i r) (s j 1) = M (s i r) (s j 0) := by
  rw [← extract j i 1 r (M * star C),← vecMul_vecMul,top,coord]

theorem lower (M : Op n) (r : Fin 4) :
    (M * star C) (s i r) (s j 0) = -M (s i r) (s j 1) := by
  rw [← extract j i 0 r (M * star C),← vecMul_vecMul,bottom,coord]

theorem herm (v w : Slot n) : conj (P v w) = P w v := by
  rw [← Complex.star_def,← Matrix.star_apply,PairedCells.self_adjoint]

include z

theorem skew : (A)ᵀ = -A := by
  have t : (P)ᵀ * C = C * P := ModeProduct.bilinear D (actual_overlap_normal β U z)
    _ PowerTrace.charge_unitary (actual_overlap_charge_bilinear β U z) _
  have y : (star C)ᵀ = C := by
    change (charge (n:=n)).map star = _
    exact ActualU2VacuumSign.charge_real
  have q := congrArg (fun M : Op n => star C * M * star C) t
  rw [← mul_assoc (star C) C,PowerTrace.charge_unitary,one_mul,mul_assoc (star C) ((P)ᵀ * C),mul_assoc (P)ᵀ,
    mul_eq_one_comm.mp PowerTrace.charge_unitary,mul_one] at q
  rw [transpose_mul,y,← q,adjoint,neg_mul,neg_neg]

theorem same : P (s i 0) (s j 0) = P (s j 1) (s i 1) := by
  have t := congrArg (fun M : Op n => M (s j 1) (s i 0)) (skew β U z)
  simpa only [transpose_apply,Matrix.neg_apply,upper,lower,neg_neg] using t

theorem cross : P (s i 0) (s j 1) = -P (s j 0) (s i 1) := by
  have t := congrArg (fun M : Op n => M (s j 0) (s i 0)) (skew β U z)
  simp only [transpose_apply,Matrix.neg_apply,lower,neg_neg] at t
  exact neg_eq_iff_eq_neg.mp t

theorem vanish : P (s i 0) (s i 1) = 0 := by
  exact neg_eq_self.mp (cross β U z i i).symm

end

/-! An individual positive-chirality charge pair has contact one. The two-pair kernel is a real minor with two squared subtractions from the product of diagonal entries. -/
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
open scoped ComplexConjugate
open WeylMaximum (weyl)
open ActualU2GWAlgebra ActualU2AdmittedSkew
local notation "J" => Site n × Fin 3
variable (i j : Site n × Fin 3)
local notation "A" => P * star C
local notation "u" => unitRow
local notation "s" => slot
local notation "F" => fun (x : Site n × Fin 3) => unitRow x 1
local notation "G" => fun (x : Site n × Fin 3) => unitRow x 0

def diagonal := (P (s i 0) (s i 0)).re

def overlapSquare := ‖P (s j 0) (s i 0)‖^2 + ‖P (s j 0) (s i 1)‖^2

def minor := diagonal U i * diagonal U j - overlapSquare U i j

theorem diagonal_cast : (diagonal U i : ℂ) = P (s i 0) (s i 0) := by
  have a := herm U (s i 0) (s i 0)
  rw [diagonal,Complex.conj_eq_iff_re.mp a]

omit [NeZero n] in
theorem single (r t : Fin 4) : unitRow i r (s j t) = if j = i ∧ t = r then 1 else 0 := by
  simp only [unitRow,Pi.single_apply,slot,Prod.mk.injEq]
  by_cases y : j = i
  · simp [y]
  simp [y]
  grind

theorem wick : pairing 1 (star C) (F i) (G i) (F j) (G j) = if i = j then 0 else 1 := by
  simp only [pairing,vecMul_one,top,bottom,single]
  by_cases y : i = j <;> simp [y,Ne.symm,eq_comm]

include z

theorem kernel :
    pairing 1 A (F i) (G i) (F j) (G j) = (minor U i j:ℂ) := by
  simp only [pairing,vecMul_one,extract,upper,lower,minor,overlapSquare,
    Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul,diagonal_cast]
  have t : P (s j 1) (s i 0) = -conj (P (s j 0) (s i 1)) := by
    rw [← herm U (s i 0) (s j 1),cross β U z i j,map_neg]
  rw [t,← herm U (s j 0) (s i 0)]
  simp only [Complex.sq_norm,Complex.normSq_eq_conj_mul_self]
  ring

end

end
end XuGap.ChiralQuartet
#print axioms XuGap.ChiralQuartet.slot
#print axioms XuGap.ChiralQuartet.unitRow
#print axioms XuGap.ChiralQuartet.read
#print axioms XuGap.ChiralQuartet.extract
#print axioms XuGap.ChiralQuartet.positive
#print axioms XuGap.ChiralQuartet.first
#print axioms XuGap.ChiralQuartet.next
#print axioms XuGap.ChiralQuartet.adjoint
#print axioms XuGap.ChiralQuartet.top
#print axioms XuGap.ChiralQuartet.bottom
#print axioms XuGap.ChiralQuartet.coord
#print axioms XuGap.ChiralQuartet.upper
#print axioms XuGap.ChiralQuartet.lower
#print axioms XuGap.ChiralQuartet.herm
#print axioms XuGap.ChiralQuartet.skew
#print axioms XuGap.ChiralQuartet.same
#print axioms XuGap.ChiralQuartet.cross
#print axioms XuGap.ChiralQuartet.vanish
#print axioms XuGap.ChiralQuartet.diagonal
#print axioms XuGap.ChiralQuartet.overlapSquare
#print axioms XuGap.ChiralQuartet.minor
#print axioms XuGap.ChiralQuartet.diagonal_cast
#print axioms XuGap.ChiralQuartet.single
#print axioms XuGap.ChiralQuartet.wick
#print axioms XuGap.ChiralQuartet.kernel
