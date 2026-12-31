import WickJets.Infinite
import WickJets.Envelope
import SignedRows.MeasuredClasses

/-! Vary the value of each existing path while keeping its type, length and cost. The original signed layer and the derivative of that whole sum use exactly the same path set. -/
namespace XuGap.WickJets
noncomputable section
open scoped BigOperators

open SignedRows RetainedPaths GroupedPaths
variable {Ω X I Y : Type} {N n k : ℕ} {α s q h : ℝ}
open scoped ContDiff
variable [MeasurableSpace Ω] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E} {K : ℕ} {D : ℝ}

structure Variation (A : Entry Ω α) (K : ℕ) (u : E) (D : ℝ) where
  value : Ω → A.Path → E → ℂ
  original : ∀ z p, value z p u = A.value z p
  measured : ∀ p a, Measurable (fun z => value z p a)
  bound : ∀ z p a, priced K a D (A.bound p) (value z p)

variable {A : Entry Ω α} (V : Variation A K u D)

def Variation.atField (w : E) : Entry Ω α where
  Path := A.Path
  value z p := V.value z p w
  length := A.length
  bound := A.bound
  len := A.len
  nn := A.nn
  controls z p := (V.bound z p w).value
  finite := A.finite

theorem Variation.at_center : V.atField u = A := by
  have eq : (fun z p => V.value z p u) = A.value :=
    funext fun z => funext fun p => V.original z p
  unfold Variation.atField
  cases A
  congr 1

omit [MeasurableSpace Ω] in
theorem bare (A : Entry Ω α) (ha : 0 ≤ α) : Summable A.bound := by
  refine Summable.of_nonneg_of_le A.nn (f := A.weight) (fun p => ?_) A.finite
  exact le_mul_of_one_le_left (A.nn p)
    (Real.one_le_exp_iff.mpr (mul_nonneg ha (A.len _)))

theorem Variation.layer_price (ha : 0 ≤ α) (z : Ω) (a : E) (j : ℕ) :
    priced K a D ‖layer (test A (fun _ : Unit => 1) (by simp)) () j‖
      (fun w => layer (V.atField w) z j) := by
  let s := lengthClass A ⁻¹' {j}
  have eq : layer (test A (fun _ : Unit => 1) (by simp)) () j =
      ((∑' p : ↥s, A.bound p.val : ℝ):ℂ) := by
    rw [layer,Complex.ofReal_tsum]
    apply tsum_congr
    intro p
    exact one_mul _
  rw [eq,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
    (tsum_nonneg (fun p : ↥s => A.nn p.val))]
  exact sum_rates _ ((bare A ha).subtype s) (fun p => V.value z p.val)
    (fun p => V.bound z p.val) a

abbrev family (A : Paths Ω α I Y) (K : ℕ) (u : E) (D : ℝ) :=
  ∀ i y, Variation (A.get i y) K u D

def varying (A : Paths Ω α I Y) (V : family A K u D) (w : E) : Paths Ω α I Y :=
  ⟨fun i j => (V i j).atField w⟩

theorem varying_measured (A : Paths Ω α I Y) (V : family A K u D) (w : E) :
    pathMeasurable (varying A V w) := fun i j p => (V i j).measured p w

end
end XuGap.WickJets
#print axioms XuGap.WickJets.Variation
#print axioms XuGap.WickJets.Variation.atField
#print axioms XuGap.WickJets.Variation.at_center
#print axioms XuGap.WickJets.bare
#print axioms XuGap.WickJets.Variation.layer_price
#print axioms XuGap.WickJets.family
#print axioms XuGap.WickJets.varying
#print axioms XuGap.WickJets.varying_measured
