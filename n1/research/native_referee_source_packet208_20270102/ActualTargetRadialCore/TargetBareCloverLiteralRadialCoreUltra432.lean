import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.PNat.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Lean.Elab.Tactic.Omega

/-! Isolated exact declaration split of the literal original target
clover finite physical read. Every declaration below is copied verbatim
from a recorded pinned source; only import/header context is reduced.
Do not coimport this split with the full original Paper.Functional,
Paper.Target or TargetBareClover graph. -/
namespace Paper
open Matrix Complex
noncomputable section
abbrev SU2 := specialUnitaryGroup (Fin 2) ℂ

def pauli : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := ![!![0,1;1,0],!![0,-Complex.I;Complex.I,0],!![1,0;0,-1]]

abbrev Lattice (N : ℕ+) := Fin 4 → ZMod N.val

def unitStep {N : ℕ+} (i : Fin 4) : Lattice N := Pi.single i 1

abbrev GaugeField (N : ℕ+) := Lattice N × Fin 4 → SU2

def plaquette {N : ℕ+} (U : GaugeField N) (x : Lattice N) (i j : Fin 4) : SU2 :=
  U (x,i) * U (x+unitStep i,j) * (U (x,j) * U (x+unitStep j,i))⁻¹

def fineSite {N : ℕ+} (x : Lattice N) : Lattice (N*2) := fun i => ((2*(x i).val+1 : ℕ) : ZMod (N*2 : ℕ+).val)

def fieldStrength {N : ℕ+} (U : GaugeField (N*2)) (x : Lattice N) (ρ σ : Fin 4) (a : Fin 3) : ℂ :=
  trace (pauli a * (plaquette U (fineSite x) ρ σ).val) / (2*I)

end
end Paper

namespace TargetReconstruction
open Paper Matrix Complex
noncomputable section
abbrev Point := Fin 4 → ℤ

abbrev Links := Point × Fin 4 → SU2

def seenLinks {N : ℕ+} (x : Lattice N) (U : GaugeField (N*2)) : Links := fun e => U (fun μ => ((2 * (x μ).valMinAbs + e.1 μ : ℤ) : ZMod (N*2 : ℕ+).val), e.2)

end
namespace BareTurned
open Paper Matrix Complex
noncomputable section
lemma inv_link (g : SU2) : (g⁻¹).val = g.val.adjugate := by
  apply left_inv_eq_right_inv (a := g.val)
  · exact congrArg Subtype.val (inv_mul_cancel g)
  · rw [Matrix.mul_adjugate, (mem_specialUnitaryGroup_iff.mp g.property).2, one_smul]
end
end BareTurned
end TargetReconstruction

namespace TargetBareClover
open TargetReconstruction Paper
open TargetReconstruction.BareTurned
open Matrix Complex
open scoped ComplexConjugate
noncomputable section
def displacement (i : Fin 4) (s : Bool) : Point :=
  if s then Pi.single i 1 else -(Pi.single i 1)

def edge (U : Links) (y : Point) (i : Fin 4) (s : Bool) : SU2 :=
  if s then U (y,i) else (U (y - Pi.single i 1,i))⁻¹

def path (U : Links) (i j : Fin 4) (s t : Bool) : SU2 :=
  edge U 1 i s * edge U (1 + displacement i s) j t

def face (U : Links) (i j : Fin 4) (s t : Bool) : SU2 :=
  path U i j s t * (path U j i t s)⁻¹

theorem face_swap (U : Links) (i j : Fin 4) (s t : Bool) :
    face U j i t s = (face U i j s t)⁻¹ := by
  simp [face]

def signal (a : Fin 3) (u : SU2) : ℂ :=
  trace (pauli a * u.val) / (2 * I)

theorem trace_inv (a : Fin 3) (u : SU2) :
    trace (pauli a * (u⁻¹).val) = -trace (pauli a * u.val) := by
  rw [inv_link,adjugate_fin_two]
  simp only [trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
  fin_cases a <;> simp [pauli] <;> ring

theorem signal_inv (a : Fin 3) (u : SU2) :
    signal a u⁻¹ = - signal a u := by
  rw [signal,trace_inv,neg_div]
  rfl

theorem pauli_self (a : Fin 3) : (pauli a)ᴴ = pauli a := by
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [pauli,conjTranspose_apply]

theorem signal_real (a : Fin 3) (u : SU2) :
    conj (signal a u) = signal a u := by
  have hi : u.valᴴ = (u⁻¹).val := by rfl
  have h : conj (trace (pauli a * u.val)) = - trace (pauli a * u.val) := by
    rw [starRingEnd_apply, ← trace_conjTranspose,conjTranspose_mul,pauli_self,hi,
      trace_mul_comm, trace_inv]
  simp only [signal,map_div₀,h,map_mul,map_ofNat,conj_I,mul_neg,neg_div_neg_eq]

def clover (U : Links) (i j : Fin 4) (a : Fin 3) : ℂ :=
  (signal a (face U i j true true) - signal a (face U i j true false)
  - signal a (face U i j false true) + signal a (face U i j false false)) / 4

def sign (s : Bool) : ℂ := if s then 1 else -1

theorem average (U : Links) (i j : Fin 4) (a : Fin 3) :
    clover U i j a =
      (∑ s, ∑ t, sign s * sign t * signal a (face U i j s t)) / 4 := by
  simp only [Fintype.sum_bool,sign,↓reduceIte,Bool.false_eq_true,clover]
  ring

theorem clover_real (U : Links) (i j : Fin 4) (a : Fin 3) :
    conj (clover U i j a) = clover U i j a := by
  simp only [clover,map_div₀,map_add,map_sub,map_ofNat,signal_real]

theorem clover_swap (U : Links) (i j : Fin 4) (a : Fin 3) :
    clover U j i a = -clover U i j a := by
  simp only [clover,face_swap U i j,signal_inv]
  ring

variable {n:ℕ+}
theorem doubled (x : ZMod n.val) :
    ((2 * x.valMinAbs + 1 : ℤ) : ZMod (n*2 : ℕ+).val) =
      ((2 * x.val + 1 : ℕ) : ZMod (n*2 : ℕ+).val) := by
  have h : (x.valMinAbs : ZMod n.val) = ((x.val : ℤ) : ZMod n.val) := by
    rw [ZMod.coe_valMinAbs,Int.cast_natCast,ZMod.natCast_zmod_val]
  obtain ⟨k,hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp h
  rw [← Int.cast_natCast, ZMod.intCast_eq_intCast_iff_dvd_sub]
  refine ⟨k,?_⟩
  rw [PNat.mul_coe,PNat.val_ofNat]
  push_cast
  linear_combination 2 * hk

def seenPoint (x : Lattice n) (y : Point) : Paper.Lattice (n*2) :=
  fun i => ((2 * (x i).valMinAbs + y i : ℤ) : ZMod (n*2 : ℕ+).val)

theorem seen_center (x : Lattice n) : seenPoint x 1 = fineSite x :=
  funext fun i => doubled (x i)

theorem seen_next (x : Lattice n) (i : Fin 4) :
    seenPoint x (1 + displacement i true) = fineSite x + unitStep i := by
  rw [← seen_center]
  funext j
  simp only [seenPoint,displacement,↓reduceIte,unitStep,Pi.add_apply,Pi.one_apply]
  rw [← add_assoc,Int.cast_add]
  by_cases e : j = i
  · subst j
    rw [Pi.single_eq_same,Pi.single_eq_same,Int.cast_one]
  · rw [Pi.single_eq_of_ne e,Pi.single_eq_of_ne e,Int.cast_zero]

theorem literal_face (x : Lattice n) (U : GaugeField (n*2)) (i j : Fin 4) :
    face (seenLinks x U) i j true true = plaquette U (fineSite x) i j := by
  change U (seenPoint x 1,i) * U (seenPoint x (1 + displacement i true),j) *
    (U (seenPoint x 1,j) * U (seenPoint x (1 + displacement j true),i))⁻¹ = _
  rw [seen_center,seen_next,seen_next]
  rfl

theorem literal_colour (x : Lattice n) (U : GaugeField (n*2)) (i j : Fin 4) (a : Fin 3) :
    signal a (face (seenLinks x U) i j true true) = fieldStrength U x i j a := by
  rw [literal_face]
  rfl

def window (y : Point) : Prop := ∀ k, -1 ≤ y k ∧ y k ≤ 2

theorem first_step (i : Fin 4) (s : Bool) (k : Fin 4) :
    -1 ≤ displacement i s k ∧ displacement i s k ≤ 1 := by
  cases s <;> by_cases e : k = i <;> simp [displacement,e]

theorem window_at (i : Fin 4) (s : Bool) : window (1 + displacement i s) := by
  intro k
  have := first_step i s k
  rw [Pi.add_apply,Pi.one_apply]
  omega

theorem window_back (i j : Fin 4) (s : Bool) :
    window (1 + displacement i s - Pi.single j 1) := by
  intro k
  have := first_step i s k
  rw [Pi.sub_apply,Pi.add_apply,Pi.one_apply]
  by_cases h : k = j
  · rw [h,Pi.single_eq_same]
    subst k
    omega
  · rw [Pi.single_eq_of_ne h]
    omega

theorem window_injective (hn : 2 ≤ n.val) (x : Lattice n) {y z : Point}
    (hy : window y) (hz : window z) :
    seenPoint x y = seenPoint x z ↔ y = z := by
  refine ⟨fun h => ?_,congrArg _⟩
  funext i
  have r := congrFun h i
  unfold seenPoint at r
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub,PNat.mul_coe,PNat.val_ofNat] at r
  have a := hy i
  have b := hz i
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs r (by omega)
  omega

end
end TargetBareClover
#print axioms TargetBareClover.literal_colour
#print axioms TargetBareClover.signal_real
#print axioms TargetBareClover.window_injective
#print axioms TargetBareClover.clover
