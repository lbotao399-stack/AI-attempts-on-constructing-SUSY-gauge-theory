import ChargeLimit.GLPrice
import ChargeLimit.ScreenInverse

/-! Mixed real log-norm derivatives. The inner derivative exists on a neighborhood, so no default value of deriv is used. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.FiniteDet

open Matrix
open Annulus (axis)
variable {I : Type} [Fintype I] [DecidableEq I] {A B C D F : Mat I I}
  {x y a b : ℝ} {f g : ℝ → ℝ → ℝ}

structure Mixed (f : ℝ → ℝ → ℝ) (q : ℝ) : Prop where
  inner : ∀ᶠ x in 𝓝 0, DifferentiableAt ℝ (f x) 0
  outer : HasDerivAt (fun x => deriv (f x) 0) q 0

lemma Mixed.sub (hf : Mixed f a) (hg : Mixed g b) :
    Mixed (fun x y => f x y - g x y) (a-b) := by
  refine ⟨?_,(hf.outer.sub hg.outer).congr_of_eventuallyEq ?_⟩
  · filter_upwards [hf.inner,hg.inner] with x hx hy using hx.sub hy
  filter_upwards [hf.inner,hg.inner] with x hx hy using (hx.hasDerivAt.sub hy.hasDerivAt).deriv

lemma Mixed.half (hf : Mixed f a) : Mixed (fun x y => f x y / 2) (a/2) := by
  refine ⟨?_,(hf.outer.div_const 2).congr_of_eventuallyEq ?_⟩
  · filter_upwards [hf.inner] with x hx using hx.div_const _
  filter_upwards [hf.inner] with x hx using (hx.hasDerivAt.div_const _).deriv

lemma Mixed.const_add (hf : Mixed f a) (c : ℝ) : Mixed (fun x y => c + f x y) a := by
  refine ⟨?_,hf.outer.congr_of_eventuallyEq ?_⟩
  · filter_upwards [hf.inner] with x hx using hx.const_add _
  filter_upwards [hf.inner] with x hx using (hx.hasDerivAt.const_add _).deriv

lemma sum {K : Type} [Fintype K] {f : K → ℝ → ℝ → ℝ} {a : K → ℝ}
    (h : ∀ k, Mixed (f k) (a k)) :
    Mixed (fun x y => ∑ k, f k x y) (∑ k, a k) := by
  have hi := eventually_all.mpr (fun k => (h k).inner)
  refine ⟨?_,(HasDerivAt.fun_sum (u:=Finset.univ)
    (A:=fun k x => deriv (f k x) 0) (fun k _ => (h k).outer)).congr_of_eventuallyEq ?_⟩
  · filter_upwards [hi] with x hx using
      (HasDerivAt.fun_sum (u:=Finset.univ) (A:=fun k => f k x)
        (fun k _ => (hx k).hasDerivAt)).differentiableAt
  filter_upwards [hi] with x hx using
    (HasDerivAt.fun_sum (u:=Finset.univ) (A:=fun k => f k x)
      (fun k _ => (hx k).hasDerivAt)).deriv

end ChargeLimit.VectorLoop.FiniteDet
