import NativeDelay.Truncate
import NativeDelay.Symmetric

/-! A period cutoff commutes with all label operations used by OneMap and the exact quarter turn. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter LevelFlow
open LatticeGap (Trajectory Renormalization)
open LatticeDag.OneMap OrderedIndex
open NativeFlow
open NativeBound
namespace NativeDelay

open LatticeGap (Factor wordWeight polyDim)
open LatticeDag.Symmetry (coeffL)
open WeightTurn
variable {tr : Trajectory} {s : ℕ → ℕ → Prop} {J : Columns} {d i N : ℕ} {v : Label}
variable {E : Region} {b : ℕ → Delay} {D : Renormalization tr}
variable {r : ℕ} {B : Label →ₗ[ℂ] Raw} {D' : Renormalization tr}
open LatticeDag.Symmetry Recon.Quarter

theorem window_refl (μ : Fin 4) (n : ℕ) (v : Label) :
    window n (lrefl μ v) = lrefl μ (window n v) := by
  simp only [window_apply, reflection_part, map_sum]

theorem window_phase (n : ℕ) (v : Label) :
    window n (lQuarter v) = lQuarter (window n v) := by
  simp only [window_apply, phase_part, map_sum]

theorem window_parity (n : ℕ) (v : Label) :
    window n (lpar v) = lpar (window n v) := by
  simp only [window_apply, parity_part, map_sum]

theorem truncate_aligned (m : ℕ → ℕ) (a : Aligned D) : Aligned (truncate D m) := by
  intro i N v γ
  change rawQuarter (D.ren i N (window (m i) v) γ) =
    D.ren i N (window (m i) (lQuarter v)) γ
  rw [window_phase]
  exact a i N _ _

theorem truncate_covariant (m : ℕ → ℕ) (a : Covariant D) :
    Covariant (truncate D m) := by
  constructor
  · intro μ v
    funext i N
    ext1 γ
    rw [frefl_apply]
    change D.ren i N (window (m i) (lrefl μ v)) γ =
      sign μ γ • refl μ (D.ren i N (window (m i) v) γ)
    rw [window_refl]
    exact of_covariant a i N μ _ γ
  · intro v
    funext i N
    ext1 γ
    rw [fpar_apply]
    change D.ren i N (window (m i) (lpar v)) γ = par (D.ren i N (window (m i) v) γ)
    rw [window_parity]
    have t := congrArg (fun b : Fam => b i N γ) (a.par (window (m i) v))
    simpa only [fpar_apply] using t

end NativeDelay

#print axioms NativeDelay.window_refl
#print axioms NativeDelay.window_phase
#print axioms NativeDelay.window_parity
#print axioms NativeDelay.truncate_aligned
#print axioms NativeDelay.truncate_covariant
