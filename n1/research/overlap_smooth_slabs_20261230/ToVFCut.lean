import ToVFClaim
import ToVJTensor

/-! Use a radial spacetime cutoff for noncompact spatial tests.
It does not affect any fixed compact test from some index onwards. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open GoT GoT.Theory OsReflection FieldReconstruction
namespace GapWords

def curtain (n : ℕ) : ContDiffBump (0 : E4) :=
  ⟨(n:ℝ)+1,(n:ℝ)+2,by positivity,by linarith⟩

def product (n : ℕ) (g : SpaceTest) (x : E4) : ℂ :=
  (curtain n x : ℂ) * (((window n).normed volume (x 0) : ℂ) * g (fun i => x i.succ))

theorem product_compact (n : ℕ) (g : SpaceTest) : HasCompactSupport (product n g) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : E4) (curtain n).rOut) ?_
  intro x hx
  have e : x ∈ Function.support (curtain n) := by
    intro h
    apply hx
    simp only [product,h,Complex.ofReal_zero,zero_mul]
  rw [(curtain n).support_eq] at e
  exact Metric.ball_subset_closedBall e

theorem product_smooth (n : ℕ) (g : SpaceTest) : ContDiff ℝ ∞ (product n g) := by
  have j (i : Fin 4) : ContDiff ℝ ∞ (fun x : E4 => x i) :=
    (EuclideanSpace.proj i : E4 →L[ℝ] ℝ).contDiff
  exact (Complex.ofRealCLM.contDiff.comp (curtain n).contDiff).mul
    ((Complex.ofRealCLM.contDiff.comp ((pulses.smooth n).comp (j 0))).mul
      (g.smooth'.comp (contDiff_pi.mpr fun i => j i.succ)))

def smear (n : ℕ) : SpaceTest →ₗ[ℂ] Test where
  toFun g := (product_compact n g).toSchwartzMap (product_smooth n g)
  map_add' := by
    intro g f
    ext x
    change product n (g+f) x = product n g x + product n f x
    simp only [product,SchwartzMap.add_apply,mul_add]
  map_smul' := by
    intro c g
    ext x
    change product n (c • g) x = c * product n g x
    simp only [product,SchwartzMap.smul_apply,smul_eq_mul]
    ring

theorem thin (s : ℝ) (h : 0 < s) :
    ∀ᶠ n in atTop, ∀ g x, x ∈ tsupport (smear n g) → |x 0| < s := by
  filter_upwards [pulses.shrink (s/2) (half_pos h)] with n hn
  intro g x hx
  have d : Continuous (fun x : E4 => |x 0|) := by fun_prop
  have a : Function.support (smear n g) ⊆ {y : E4 | |y 0| ≤ s/2} := by
    intro y hy
    change |y 0| ≤ s/2
    apply le_of_lt
    apply hn
    intro z
    apply hy
    change product n g y = 0
    simp only [product,z,Complex.ofReal_zero,zero_mul,mul_zero]
  exact lt_of_le_of_lt (closure_minimal a (isClosed_le d continuous_const) hx) (half_lt_self h)

#print axioms GapWords.curtain
#print axioms GapWords.product
#print axioms GapWords.product_compact
#print axioms GapWords.product_smooth
#print axioms GapWords.smear
#print axioms GapWords.thin
end GapWords
