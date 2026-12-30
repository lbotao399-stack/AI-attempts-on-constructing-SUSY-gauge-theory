import OrderedMass.Mix

/-! Polynomial evaluation on an analytic family, using only values on the original span. -/
noncomputable section
namespace OrderedMass
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Polynomial MeasureTheory LatticeGap XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.Compact
variable {n : ℕ} [NeZero n]
open Metric
variable {R : ℝ} {A B : ℂ → Config n → Obs n}

def polynomialMap (n : ℕ) [NeZero n] (β b : ℝ) :
    (Config n → Obs n) →ₗ[ℂ] ℂ[X] :=
  Classical.choose (functional n β b).exists_extend

theorem polynomialMap_good (β b : ℝ) {V : Config n → Obs n} (h : V ∈ Good n) :
    polynomialMap n β b V = reading β b ⟨V,h⟩ :=
  DFunLike.congr_fun (Classical.choose_spec (functional n β b).exists_extend) ⟨V,h⟩

def amplitude (β b : ℝ) (A : ℂ → Config n → Obs n) (s : ℂ) : ℂ :=
  (polynomialMap n β b (A s)).eval s

def empty (n : ℕ) [NeZero n] (β b : ℝ) (s : ℂ) : ℂ := (partition n β b).eval s

theorem amplitude_real (β b : ℝ) (h : A ∈ mix n R) (t : ℝ) :
    amplitude β b A t = integral β b (A (t:ℂ)) t := by
  rw [amplitude, polynomialMap_good β b (mixed_good h _), reading_real]

theorem normalized_real (β b : ℝ) (h : A ∈ mix n R) (t : ℝ) :
    amplitude β b A t / empty n β b t = expect β (t*b) (A (t:ℂ)) := by
  rw [amplitude_real β b h, empty, partition_real]
  rfl

theorem empty_regular (n : ℕ) [NeZero n] (β b : ℝ) :
    DiffContOnCl ℂ (empty n β b) (ball 0 R) :=
  (partition n β b).differentiable.diffContOnCl

theorem amplitude_regular (β b : ℝ) (h : A ∈ mix n R) :
    DiffContOnCl ℂ (amplitude β b A) (ball 0 R) := by
  unfold amplitude
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g,hg,B,hB,rfl⟩ := hx
    simp only [map_smul, eval_smul]
    exact hg.smul (polynomialMap n β b B).differentiable.diffContOnCl
  | zero =>
    simp only [Pi.zero_apply, map_zero, eval_zero]
    exact diffContOnCl_const
  | add a b' _ _ ih jh =>
    simp only [Pi.add_apply, map_add, eval_add]
    exact ih.add jh
  | smul c a _ ih =>
    simp only [Pi.smul_apply, map_smul, eval_smul]
    exact ih.const_smul c

#print axioms OrderedMass.polynomialMap
#print axioms OrderedMass.polynomialMap_good
#print axioms OrderedMass.amplitude
#print axioms OrderedMass.empty
#print axioms OrderedMass.amplitude_real
#print axioms OrderedMass.normalized_real
#print axioms OrderedMass.empty_regular
#print axioms OrderedMass.amplitude_regular

end OrderedMass
end
