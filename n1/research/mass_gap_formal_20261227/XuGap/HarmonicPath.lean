import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import XuGap.CartesianTurn

/-!
# Continuing the finite-dimensional angular action

Only the representation matrices continue in this argument.
No separated correlator or OPE remainder is evaluated at a
complex angle.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

attribute [local instance] sphere_compact

variable {α : Type}
variable {ρ : SphereLaw} {G : SphereFlows α}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable (A : AngleModes ρ G E)
variable [Fintype α]

theorem entire_real_axis {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [CompleteSpace Y] {f g : ℂ → Y} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (e : ∀ x : ℝ, f x = g x) : f = g := by
  have h : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto (0:ℝ)).mono_left
          (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact Complex.ofReal_ne_zero.mpr hx
  exact (hf.differentiableOn.analyticOnNhd isOpen_univ).eq_of_frequently_eq
    (hg.differentiableOn.analyticOnNhd isOpen_univ) (h.frequently (Frequently.of_forall e))

structure HarmonicPath (A : AngleModes ρ G E) where
  T : ℂ → Module.End ℂ E
  xyz : ℂ → Fin 4 → Fin 4 → ℂ
  modes : ∀ f, Differentiable ℂ (fun z => T z f)
  rows : ∀ i j, Differentiable ℂ (fun z => xyz z i j)
  realTurn : ∀ t : ℝ, HarmonicTurn A (T t)
  vector : ∀ t : ℝ, (realTurn t).onVectors (xyz t)

variable {A} (D : HarmonicPath A)

theorem HarmonicPath.fixes (ω : UnitSphere₃)
    (h : ∀ t, (D.realTurn t).rot ω.val = ω.val) (z : ℂ) :
    D.T z (A.eval ω) = A.eval ω := by
  letI := FiniteDimensional.complete ℂ E
  have e (x : ℝ) : D.T x (A.eval ω) = A.eval ω :=
    ((D.realTurn x).move ω).trans (congrArg A.eval (Subtype.ext (h x)))
  exact congrFun (entire_real_axis (D.modes (A.eval ω))
    (differentiable_const (A.eval ω)) e) z

theorem HarmonicPath.shift (f : E) (j : Fin 4) (z : ℂ) :
    (∑ k, D.xyz z j k • modeLift (D.T z) (A.shift f k)) = A.shift (D.T z f) j := by
  letI := FiniteDimensional.complete ℂ E
  have hx (k : Fin 4) :
      Differentiable ℂ (fun a => modeLift (D.T a) (A.shift f k)) :=
    (differentiable_const (A.shift f k).1).prodMk (D.modes (A.shift f k).2)
  have ha : Differentiable ℂ
      (fun a => ∑ k, D.xyz a j k • modeLift (D.T a) (A.shift f k)) :=
    Differentiable.sum (fun k _ => (D.rows j k).smul (hx k))
  have hb : Differentiable ℂ (fun a => A.shift (D.T a f) j) := by
    simp_rw [A.shift_eq]
    exact (A.shiftMap j).toContinuousLinearMap.differentiable.comp (D.modes f)
  exact congrFun (entire_real_axis ha hb (fun x =>
    (D.realTurn x).shift (D.vector x) f j)) z

#print axioms XuGap.entire_real_axis
#print axioms XuGap.HarmonicPath.fixes
#print axioms XuGap.HarmonicPath.shift

end XuGap
