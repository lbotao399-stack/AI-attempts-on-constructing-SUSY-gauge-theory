import LocalBounds.ComplexJet
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
/-! Analytic continuation on an algebraic point-field space.
Test by all algebraic linear forms. This gives continuation into
any linear subspace without a topology or closure on the fields. -/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff ENat Matrix MatrixGroups
namespace XuGap
open Compose UniformGradient
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {A : SL2 →* (V ≃ₗ[ℂ] V)}
    {x y : V} {f g : ℂ → V} {z : Z}

def Compose.entireFields (f : ℂ → V) : Prop :=
  ∀ l : V →ₗ[ℂ] ℂ, Differentiable ℂ (fun u => l (f u))

theorem Compose.entire_const (x : V) : entireFields (fun _ => x) :=
  fun _ => differentiable_const _

theorem Compose.entire_add (a : entireFields f) (b : entireFields g) :
    entireFields (fun u => f u + g u) := by
  intro l
  simpa only [map_add] using (a l).add (b l)

theorem Compose.entire_mul {p : ℂ → ℂ} (a : Differentiable ℂ p) (b : entireFields f) :
    entireFields (fun u => p u • f u) := by
  intro l
  simpa only [map_smul,smul_eq_mul] using a.mul (b l)

theorem Compose.entire_map (L : V →ₗ[ℂ] W) (a : entireFields f) :
    entireFields (fun u => L (f u)) :=
  fun l => a (l.comp L)

theorem Compose.entire_sum {ι : Type} (s : Finset ι) (F : ι → ℂ → V)
    (a : ∀ i, entireFields (F i)) :
    entireFields (fun u => ∑ i ∈ s, F i u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using entire_const (0:V)
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using entire_add (a i) ih

theorem Compose.entire_line {u : ℂ} (hu : u ≠ 0) (h : entireFields f)
    (a : ∀ t : ℝ, f (u*t) = 0) (w : ℂ) : f w = 0 := by
  apply separate_linear
  intro l
  have hv : Tendsto (fun t : ℝ => u*t) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using ((continuous_const.mul Complex.continuous_ofReal).tendsto
        (0:ℝ) : Tendsto (fun t : ℝ => u*t) (𝓝 0) _).mono_left
          (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_ne_zero hu (Complex.ofReal_ne_zero.mpr ht)
  have an : AnalyticOnNhd ℂ (fun r => l (f r)) univ :=
    fun r _ => (h l).analyticAt r
  have e : (fun r => l (f r)) = fun _ => l 0 :=
    an.eq_of_frequently_eq analyticOnNhd_const
      (hv.frequently (Frequently.of_forall fun t => congrArg l (a t)))
  exact congrFun e w

theorem Compose.entire_mem {u : ℂ} (hu : u ≠ 0) (h : entireFields f)
    (S : Submodule ℂ V) (a : ∀ t : ℝ, f (u*t) ∈ S) (w : ℂ) : f w ∈ S :=
  (Submodule.Quotient.mk_eq_zero S).mp
    (entire_line hu (entire_map S.mkQ h)
      (fun t => (Submodule.Quotient.mk_eq_zero S).mpr (a t)) w)

theorem Compose.entire_unique (h : entireFields f) (k : entireFields g)
    (a : ∀ t : ℝ, f t = g t) (w : ℂ) : f w = g w := by
  have d : entireFields (fun u => f u - g u) := by
    intro l
    simpa only [map_sub] using (h l).sub (k l)
  exact sub_eq_zero.mp (entire_line one_ne_zero d (fun t => by simp [a t]) w)

#print axioms XuGap.Compose.entire_const
#print axioms XuGap.Compose.entire_add
#print axioms XuGap.Compose.entire_mul
#print axioms XuGap.Compose.entire_map
#print axioms XuGap.Compose.entire_sum
#print axioms XuGap.Compose.entire_line
#print axioms XuGap.Compose.entire_mem
#print axioms XuGap.Compose.entire_unique
end XuGap
