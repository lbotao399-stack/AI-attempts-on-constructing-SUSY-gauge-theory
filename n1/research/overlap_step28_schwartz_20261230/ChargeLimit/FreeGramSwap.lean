import ChargeLimit.FreeGramCompare

/-! The manuscript also writes the direct insertion before its reflection. The odd swap costs exactly one minus sign. -/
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

def linear (N : ℕ+) : Submodule ℂ (Grassmann N) :=
  LinearMap.range (ExteriorAlgebra.ι ℂ : (Component N → ℂ) →ₗ[ℂ] Grassmann N)

lemma linear_swap {A B : Grassmann N} (ha : A ∈ linear N) (hb : B ∈ linear N) :
    A * B = -(B * A) := by
  obtain ⟨u,rfl⟩ := ha
  obtain ⟨v,rfl⟩ := hb
  exact eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)

lemma insertion_mem (a : ℝ) (w : ℂ) (f : Test) (v : Row) (U : GaugeField (N*2)) :
    insertion a w f v U ∈ linear N := by
  unfold insertion sumRow contractRow data Clover.letter
  refine (linear N).smul_mem _ (Submodule.sum_mem _ fun x _ =>
    (linear N).smul_mem _ (Submodule.sum_mem _ fun i _ =>
      (linear N).smul_mem _ (Submodule.sum_mem _ fun j _ =>
        (linear N).smul_mem _ ?_)))
  exact ⟨_,rfl⟩

lemma insertion_smooth (N : ℕ+) (a : ℝ) (w : ℂ) (f : Test) (v : Row) :
    Smooth (insertion (N:=N) a w f v) := by
  have hs (x : Lattice N) : Smooth (fun U => contractRow v (data x U)) :=
    smooth_combo (F:=fun i U => data x U i)
      (fun i => Clover.letter_smooth x i.1.val.1 i.1.val.2 i.2) v
  have ht : Smooth (sumRow (N:=N) a f v) :=
    smooth_combo (F:=fun x U => contractRow v (data x U)) hs (fun x => f (position a x))
  exact ht.map (w⁻¹ • LinearMap.id)

theorem swap (N : ℕ+) (a β : ℝ) (c : SU2 → ℝ) (w w' : ℂ) (g : Test) (α : Fin 4) :
    pair (N:=N) β c (insertion a w g (word (unitSpin α)))
        (insertion a w' (reflect g) (mirrorRow (unitSpin α))) =
      -unnormalized N a β c w w' g α := by
  let P := insertion (N:=N) a w g (word (unitSpin α))
  let R := insertion (N:=N) a w' (reflect g) (mirrorRow (unitSpin α))
  have he : (fun U => P U * R U) = fun U => (-1:ℂ) • (R U * P U) := by
    funext U
    rw [neg_one_smul]
    exact linear_swap (insertion_mem ..) (insertion_mem ..)
  change expectation β c (fun U => P U * R U) = -expectation β c (fun U => R U * P U)
  rw [he,expect_scale,neg_one_mul]

end ChargeLimit.FreeGram
