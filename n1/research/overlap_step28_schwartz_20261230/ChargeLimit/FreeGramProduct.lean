import ChargeLimit.FreeGramColumn

/-! Bilinearity for products of two summed insertions inside the original signed density. -/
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

variable {ι : Type} [Fintype ι] {O B : Observable N} {F : ι → Observable N}

lemma pair_left (β : ℝ) (hc : IsCutoff c) (h : ∀ i, Smooth (F i))
    (hb : Smooth B) (z : ι → ℂ) :
    pair β c (fun U => ∑ i, z i • F i U) B =
      ∑ i, z i * pair β c (F i) B := by
  simp only [pair,Finset.sum_mul,smul_mul_assoc]
  exact expect_combo (F:=fun i U => F i U * B U)
    (fun i => readable β hc ((h i).mul hb).tame) z

lemma pair_right (β : ℝ) (hc : IsCutoff c) (ho : Smooth O)
    (h : ∀ i, Smooth (F i)) (z : ι → ℂ) :
    pair β c O (fun U => ∑ i, z i • F i U) =
      ∑ i, z i * pair β c O (F i) := by
  simp only [pair,Finset.mul_sum,mul_smul_comm]
  exact expect_combo (F:=fun i U => O U * F i U)
    (fun i => readable β hc (ho.mul (h i)).tame) z

lemma pair_scale (β : ℝ) (c : SU2 → ℝ) (z y : ℂ) (O B : Observable N) :
    pair β c (fun U => z • O U) (fun U => y • B U) =
      z * y * pair β c O B := by
  simp only [pair,smul_mul_assoc,mul_smul_comm,smul_smul]
  rw [mul_comm y z]
  exact expect_scale β c (z*y) (fun U => O U * B U)

lemma smooth_combo (h : ∀ i, Smooth (F i)) (z : ι → ℂ) :
    Smooth (fun U => ∑ i, z i • F i U) :=
  Smooth.sum _ fun i => (h i).map (z i • LinearMap.id)

lemma pack_smooth (N : ℕ+) (a : ℝ) (Z : Normalizer) (f : Test) (v : Row) :
    Smooth (packRow (N:=N) a Z f v) := by
  unfold packRow contractRow
  exact smooth_combo (column_smooth N a Z f) v

def table (N : ℕ+) (a β : ℝ) (c : SU2 → ℝ) (Z : Normalizer) (g : Test) : Table :=
  Matrix.of fun i j => pair (N:=N) β c (column a Z (reflect g) i) (column a Z g j)

theorem test_pair (N : ℕ+) (a β : ℝ) (hc : IsCutoff c) (Z : Normalizer)
    (g : Test) (v u : Spin) :
    test (table N a β c Z g) v u =
      pair (N:=N) β c (packRow a Z (reflect g) (mirrorRow v)) (packRow a Z g (word u)) := by
  rw [show pair (N:=N) β c (packRow a Z (reflect g) (mirrorRow v)) (packRow a Z g (word u)) =
      _ from pair_left β hc (column_smooth N a Z (reflect g)) (pack_smooth N a Z g (word u)) (mirrorRow v)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show pair (N:=N) β c (column a Z (reflect g) i) (packRow a Z g (word u)) = _ from
    pair_right β hc (column_smooth N a Z (reflect g) i) (column_smooth N a Z g) (word u),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _

end ChargeLimit.FreeGram
