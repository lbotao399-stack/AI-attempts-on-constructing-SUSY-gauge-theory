import XuGap.ActualFiniteSU2OverlapU01
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
namespace XuGap.ActualMicroscopicRowsU01
noncomputable section
open scoped Matrix BigOperators
open XuGap.ActualFiniteSU2OverlapU01

abbrev Step := Fin 4 × Bool

def retreat {n : ℕ} [NeZero n] (x : Site n) (μ : Fin 4) : Site n :=
  (if μ=0 then x.1-1 else x.1,
   if μ=1 then x.2.1-1 else x.2.1,
   if μ=2 then x.2.2.1-1 else x.2.2.1,
   if μ=3 then x.2.2.2-1 else x.2.2.2)

def move {n : ℕ} [NeZero n] (x : Site n) (s : Step) : Site n :=
  if s.2 then advance x s.1 else retreat x s.1

def edge {n : ℕ} [NeZero n] (U : Config n) (x : Site n) (s : Step) : Mat2 :=
  if s.2 then fundamental (U (x,s.1))
  else star (fundamental (U (retreat x s.1,s.1)))

def holonomy {n : ℕ} [NeZero n] (U : Config n) : Site n → List Step → Mat2
  | _, [] => 1
  | x, s::ss => edge U x s * holonomy U (move x s) ss

/-- Four positively oriented clover leaves, all based at the given site,
exactly as in ward20_current_and_defect.md §2. -/
def cloverLeaves (ρ σ : Fin 4) : Fin 4 → List Step :=
  ![[(ρ,true),(σ,true),(ρ,false),(σ,false)],
    [(σ,true),(ρ,false),(σ,false),(ρ,true)],
    [(ρ,false),(σ,false),(ρ,true),(σ,true)],
    [(σ,false),(ρ,true),(σ,true),(ρ,false)]]

def clover {n : ℕ} [NeZero n] (U : Config n) (x : Site n) (ρ σ : Fin 4) : Mat2 :=
  (1/8:ℂ) • ∑ p : Fin 4,
    (holonomy U x (cloverLeaves ρ σ p) - star (holonomy U x (cloverLeaves ρ σ p)))

-- The physical gauge source basis T_a=-i σ_a/2, not the scale-free
-- i-Pauli basis used only to describe identical Ad matrix entries.
def physicalGenerator (a : Fin 3) : Mat2 := (-1/2:ℂ) • colorBasis a

def curvatureCoord {n : ℕ} [NeZero n] (U : Config n) (x : Site n)
    (ρ σ : Fin 4) (a : Fin 3) : ℝ :=
  -2 * traceReal (physicalGenerator a * clover U x ρ σ)

def gammaBivector (ρ σ : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  (1/2:ℂ) • (gammaSpin ρ * gammaSpin σ - gammaSpin σ * gammaSpin ρ)

def curvatureSpin {n : ℕ} [NeZero n] (U : Config n) (x : Site n) (a : Fin 3) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  (1/2:ℂ) • ∑ ρ : Fin 4, ∑ σ : Fin 4,
    (curvatureCoord U x ρ σ a : ℂ) • gammaBivector ρ σ

-- Raw native physical S_mu and gamma(F) source, before composite fit.
def supercurrentRow {n : ℕ} [NeZero n] (U : Config n) (x : Site n)
    (μ α : Fin 4) : Slot n → ℂ :=
  fun i => if i.1=x then
    (curvatureSpin U x i.2.2 * gammaSpin μ) α i.2.1 else 0
def curvatureTraceRow {n : ℕ} [NeZero n] (U : Config n) (x : Site n)
    (α : Fin 4) : Slot n → ℂ :=
  fun i => if i.1=x then curvatureSpin U x i.2.2 α i.2.1 else 0

theorem supercurrent_offsite {n : ℕ} [NeZero n] (U : Config n) (x : Site n)
    (μ α : Fin 4) (i : Slot n) (h : i.1≠x) : supercurrentRow U x μ α i=0 := by
  simp [supercurrentRow,h]

theorem trace_offsite {n : ℕ} [NeZero n] (U : Config n) (x : Site n)
    (α : Fin 4) (i : Slot n) (h : i.1≠x) : curvatureTraceRow U x α i=0 := by
  simp [curvatureTraceRow,h]

theorem seam_at_cut {n : ℕ} (x : Site n) (μ : Fin 4)
    (h : (coord x μ).val+1=n) : spinSeam x μ=-1 := by simp [spinSeam,h]
theorem seam_off_cut {n : ℕ} (x : Site n) (μ : Fin 4)
    (h : (coord x μ).val+1≠n) : spinSeam x μ=1 := by simp [spinSeam,h]

/-- Literal renormalized-vacuum interface: arbitrary raw current rows,
including the actual clover rows above, are read using the same fixed
regulator's original denominator. No source-dependent vacuum. -/
theorem fixed_clover_pair_same_denominator (r : FixedRegulator)
    (f : r.gaugeConfig → Fin 2 → r.slots → ℂ) :
    r.originalExpectation 2 f =
      numerator r.beta masslessTuning 2 f / r.originalDenominator := rfl

theorem chargeSpin_literal : chargeSpin=!![0,-1,0,0;1,0,0,0;0,0,0,1;0,0,-1,0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [chargeSpin,spinJ,gradingSpin,Matrix.mul_apply,Fin.sum_univ_four] <;>
    simp only [show (2:Fin 4)=Fin.succ (Fin.succ 0) from rfl,
      show (3:Fin 4)=Fin.succ (Fin.succ (Fin.succ 0)) from rfl,
      show (2:Fin 3)=Fin.succ (Fin.succ 0) from rfl,
      Matrix.cons_val_succ,Matrix.cons_val_zero] <;> norm_num

theorem adjColor_physical (u : SU2) (a b : Fin 3) :
    adjColor u a b = -2*traceReal
      (physicalGenerator a * fundamental u * physicalGenerator b * star (fundamental u)) := by
  unfold adjColor physicalGenerator traceReal
  simp only [smul_mul_assoc,mul_smul_comm,smul_smul,Matrix.trace_smul]
  norm_num [Complex.mul_re]
  ring

theorem retreat_advance {n : ℕ} [NeZero n] (x : Site n) (μ : Fin 4) :
    retreat (advance x μ) μ=x := by
  fin_cases μ <;> simp [advance,retreat]

theorem advance_comm {n : ℕ} [NeZero n] (x : Site n) (μ ν : Fin 4) :
    advance (advance x μ) ν=advance (advance x ν) μ := by
  fin_cases μ <;> fin_cases ν <;> simp [advance]

theorem first_leaf_plaquette {n : ℕ} [NeZero n] (U : Config n) (x : Site n)
    (ρ σ : Fin 4) :
    holonomy U x (cloverLeaves ρ σ 0)=plaquette U x ρ σ := by
  simp [cloverLeaves,holonomy,move,edge,plaquette]
  rw [advance_comm x ρ σ,retreat_advance,retreat_advance]
  simp [mul_assoc]

#print axioms chargeSpin_literal
#print axioms adjColor_physical
#print axioms retreat_advance
#print axioms advance_comm
#print axioms first_leaf_plaquette
#print axioms supercurrent_offsite
#print axioms trace_offsite
#print axioms seam_at_cut
#print axioms seam_off_cut
#print axioms fixed_clover_pair_same_denominator
end
end XuGap.ActualMicroscopicRowsU01
