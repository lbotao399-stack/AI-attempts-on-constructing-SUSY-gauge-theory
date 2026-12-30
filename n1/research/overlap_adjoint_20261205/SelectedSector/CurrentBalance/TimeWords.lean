import SelectedSector.PositivePlane
import SelectedSector.CurrentPulse

/-! The spin labels have separate reflected squares. Expand both slots of the current vector on the same generating labels. The reflected coefficient is conjugated. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open GoT LatticeGap LatticeDag.BoundsSplit
variable {tr : Trajectory} {D : Notes tr} {i N : ℕ}

structure TimeCurrent (D : Notes tr) where
  count : ℕ
  label : Fin 2 → Fin count → Label
  member : ∀ α j, label α j ∈ D.G
  coeff : Fin 2 → Fin count → ℂ

variable (U : TimeCurrent D)

def TimeCurrent.vector (α : Fin 2) : Label :=
  ∑ j, U.coeff α j • U.label α j

def TimeCurrent.word (f : Fin 4 → Test) (α : Fin 2) (s : Fin 4 × Fin U.count) : Word :=
  [(U.label α s.2,f s.1)]

def TimeCurrent.weight (α : Fin 2) (s : Fin 4 × Fin U.count) : ℂ :=
  (pulseWeight s.1:ℂ) * U.coeff α s.2

def TimeCurrent.entry (i N : ℕ) (α : Fin 2) (f g : Test) :=
  (∑ j, ∑ k, star (U.coeff α j) * U.coeff α k *
    wordVal D.R D.z i N (reflW D.θ 0 [(U.label α j,f)] ++ [(U.label α k,g)])).re

def TimeCurrent.trace (i N : ℕ) (f g : Test) := ∑ α, U.entry i N α f g

def pulseForm (A : Fin 4 → Fin 4 → ℝ) :=
  ∑ j, ∑ k, pulseWeight j * pulseWeight k * A j k

theorem TimeCurrent.expand (i N : ℕ) (f : Fin 4 → Test) (α : Fin 2) :
    halfLine D i N (U.word f α) (U.weight α) =
      pulseForm (fun j k => U.entry i N α (f j) (f k)) := by
  simp only [halfLine,Fintype.sum_prod_type,pulseForm,TimeCurrent.entry,
    Complex.re_sum,Finset.mul_sum,TimeCurrent.weight,TimeCurrent.word]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => ?_
  simp only [star_mul',Complex.star_def,Complex.conj_ofReal]
  rw [show ∀ x y z : ℂ, ((pulseWeight j:ℂ) * x) * (pulseWeight k * y) * z =
      (((pulseWeight j * pulseWeight k:ℝ):ℂ) * (x * y * z)) by
      intros; push_cast; ring,Complex.re_ofReal_mul]

#print axioms XuGap.SelectedSector.TimeCurrent
#print axioms XuGap.SelectedSector.TimeCurrent.vector
#print axioms XuGap.SelectedSector.TimeCurrent.word
#print axioms XuGap.SelectedSector.TimeCurrent.weight
#print axioms XuGap.SelectedSector.TimeCurrent.entry
#print axioms XuGap.SelectedSector.TimeCurrent.trace
#print axioms XuGap.SelectedSector.pulseForm
#print axioms XuGap.SelectedSector.TimeCurrent.expand
end XuGap.SelectedSector
