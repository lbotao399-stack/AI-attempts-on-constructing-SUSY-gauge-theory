import TraceSpin.Doublet
import MassScalar.Trace
import LatticeDag.Split.Charges.Half

/-! The trace error transforms as a dotted spinor even before any transformation law for the axial current is imposed. -/

noncomputable section

open Filter Topology Set Function
open Complex Matrix GoT GoT.Theory GoT.WardLib LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.FieldNodes LatticeDag.Symmetry
open LatticeDag.RingSplit
open scoped SchwartzMap ComplexConjugate InnerProductSpace
open MeasureTheory LatticeDag.Action LatticeDag.Charges LatticeDag.WardLabels
namespace TraceSpin

variable {T : Theory}

def j (T : Theory) (b k i) := T.bi (fun μ => T.J μ i) b k

def residual (T : Theory) (r : ℂ) (k : Fin 2) :=
  j T 1 k 0 - j T 0 k 1 - (2*r) • T.lamb k

theorem trace_of_zero {r : ℂ} (z : ∀ k, residual T r k = 0) (i b k) :
    T.bi (fun μ => T.J μ i) b k - T.bi (fun μ => T.J μ b) i k =
      (2*r*eps i b) • T.lamb k := by
  have e := sub_eq_zero.mp (z k)
  change j T b k i - j T i k b = _
  fin_cases i <;> fin_cases b <;> norm_num [eps] <;> first | exact e | rw [← e]; abel

theorem contract_two (A : SL2) (D : Fin 2 → Fin 2 → T.L) :
    (∑ a, ∑ b, ((A⁻¹).1 0 a * (A⁻¹).1 1 b) • D b a) -
    (∑ a, ∑ b, ((A⁻¹).1 1 a * (A⁻¹).1 0 b) • D b a) = D 1 0 - D 0 1 := by
  have k := (A⁻¹).property
  rw [Matrix.det_fin_two] at k
  simp only [Fin.sum_univ_two]
  calc
    _ = ((A⁻¹).1 0 0 * (A⁻¹).1 1 1 - (A⁻¹).1 0 1 * (A⁻¹).1 1 0) • (D 1 0 - D 0 1) := by module
    _ = _ := by rw [k,one_smul]

theorem spin_trace (cs : CurrentSpinT T) (A B : SL2) (k : Fin 2) :
    T.rot (A,B) (j T 1 k 0 - j T 0 k 1) =
      ∑ c, (B⁻¹).1 k c • (j T 1 c 0 - j T 0 c 1) := by
  simp only [j,map_sub,MassScalar.tensor_action cs]
  have shift (a b : Fin 2) :
      (∑ x, ∑ y, ∑ c, ((A⁻¹).1 a x * ((A⁻¹).1 b y * (B⁻¹).1 k c)) • j T y c x) =
      ∑ c, (B⁻¹).1 k c • ∑ x, ∑ y, ((A⁻¹).1 a x * (A⁻¹).1 b y) • j T y c x := by
    conv_rhs => simp only [Finset.smul_sum]
    rw [MassScalar.last_first (fun c x y => ((A⁻¹).1 a x * ((A⁻¹).1 b y * (B⁻¹).1 k c)) • j T y c x)]
    simp only [Finset.smul_sum,smul_smul,mul_comm,mul_assoc,mul_left_comm]
  unfold j at shift
  rw [shift,shift,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← smul_sub]
  exact congrArg ((B⁻¹).1 k c • ·) (contract_two (T := T) A (fun b i => j T b c i))

theorem residual_spin (r : ℂ) (cs : CurrentSpinT T) (s : ChargeSpinT T)
    (b : ∀ g, T.rot g T.φb = T.φb) : Dotted T (residual T r) := by
  intro A B k
  rw [residual,map_sub,spin_trace cs,map_smul,Theory.lamb,s.spinb,b,Finset.smul_sum,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [residual,smul_comm (2*r),← smul_sub,Theory.lamb]

end TraceSpin

#print axioms TraceSpin.trace_of_zero
#print axioms TraceSpin.contract_two
#print axioms TraceSpin.spin_trace
#print axioms TraceSpin.residual_spin
