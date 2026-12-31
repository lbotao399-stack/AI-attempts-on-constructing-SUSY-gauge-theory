import ChargeLimit.FreeGramSite

/-! The finite-regulator sums for the 24 clover observables. The two physical scales, slot weight and current column, are kept distinct. -/
noncomputable section
open Paper Matrix MeasureTheory Filter
open scoped Matrix.Norms.L2Operator Topology SchwartzMap InnerProductSpace
namespace ChargeLimit.FreeGram
open Cube Tubes
variable {g : Test} {p : Space × Space}
open LatticeWard (pair expect_combo expect_scale readable Observable)
open ChargeLimit.Finite Contact
variable {N : ℕ+} {a β : ℝ} {c : SU2 → ℝ} {Z : Normalizer}
variable {f : Test} {α : Fin 4} {w : ℂ}

def column (a : ℝ) (Z : Normalizer) (f : Test) (i : Cube.Input) : Observable N :=
  fun U => ∑ x : Lattice N, ((a:ℂ)^4 * f (position a x)) • act Z (data x U) i

def packRow (a : ℝ) (Z : Normalizer) (f : Test) (v : Row) : Observable N :=
  fun U => contractRow v (fun i => column a Z f i U)

def sumRow (a : ℝ) (f : Test) (v : Row) : Observable N :=
  fun U => ∑ x : Lattice N, f (position a x) • contractRow v (data x U)

def insertion (a : ℝ) (w : ℂ) (f : Test) (v : Row) : Observable N :=
  fun U => w⁻¹ • sumRow a f v U

def coeff (a : ℝ) (w z : ℂ) := (a:ℂ)^4 * z * w

lemma column_smooth (N : ℕ+) (a : ℝ) (Z : Normalizer) (f : Test) (i : Cube.Input) :
    Smooth (column (N:=N) a Z f i) :=
  Smooth.sum _ fun x => (Smooth.sum Finset.univ fun j : Cube.Input =>
    (Clover.letter_smooth x j.1.val.1 j.1.val.2 j.2).map
      (Z i j • LinearMap.id)).map (((a:ℂ)^4 * f (position a x)) • LinearMap.id)

lemma pack_eq (a : ℝ) (Z : Normalizer) (f : Test) (v : Row) (U : GaugeField (N*2)) :
    packRow a Z f v U =
      ∑ x : Lattice N, ((a:ℂ)^4 * f (position a x)) • contractRow v (act Z (data x U)) := by
  simp only [packRow,contractRow,column,Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

lemma pull_row (a : ℝ) (hw : w ≠ 0) (f : Test) (v : Row) (z : ℂ)
    (h : ∀ x : Cube.Input → Grassmann N, contractRow v (act Z x) = z • contractRow v x)
    (U : GaugeField (N*2)) :
    packRow a Z f v U = coeff a w z • insertion a w f v U := by
  rw [pack_eq,coeff,insertion,mul_smul,smul_inv_smul₀ hw,sumRow,Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [h,smul_smul,smul_smul,mul_right_comm]

end ChargeLimit.FreeGram
