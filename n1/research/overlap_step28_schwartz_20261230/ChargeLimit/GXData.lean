import ChargeLimit.GDMixed

/-! Two independent real amplitudes. Keep genuine inner derivatives throughout a neighborhood of the outer origin. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.FiniteDet

open Matrix
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g : ℝ → ℝ → E} {d a b c t u v w : E}

structure Data2 (f : ℝ → ℝ → E) (d a b c : E) : Prop where
  value : f 0 0 = d
  first : HasDerivAt (fun x => f x 0) a 0
  second : HasDerivAt (f 0) b 0
  near : ∀ᶠ x in 𝓝 0, DifferentiableAt ℝ (f x) 0
  cross : HasDerivAt (fun x => deriv (f x) 0) c 0

lemma Data2.const (d : E) : Data2 (fun _ _ => d) d 0 0 0 := by
  refine ⟨rfl,hasDerivAt_const ..,hasDerivAt_const ..,
    Eventually.of_forall fun _ => differentiableAt_const _,?_⟩
  simp only [deriv_const]
  exact hasDerivAt_const ..

lemma Data2.add (hf : Data2 f d a b c) (hg : Data2 g t u v w) :
    Data2 (fun x y => f x y + g x y) (d+t) (a+u) (b+v) (c+w) := by
  refine ⟨by rw [hf.value,hg.value],hf.first.add hg.first,hf.second.add hg.second,?_,
    (hf.cross.add hg.cross).congr_of_eventuallyEq ?_⟩
  · filter_upwards [hf.near,hg.near] with x h k using h.add k
  filter_upwards [hf.near,hg.near] with x h k using (h.hasDerivAt.add k.hasDerivAt).deriv

lemma Data2.map {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (hf : Data2 f d a b c)
    (L : E →L[ℝ] F) :
    Data2 (fun x y => L (f x y)) (L d) (L a) (L b) (L c) := by
  refine ⟨by rw [hf.value],L.hasFDerivAt.comp_hasDerivAt 0 hf.first,
    L.hasFDerivAt.comp_hasDerivAt 0 hf.second,?_,
    (L.hasFDerivAt.comp_hasDerivAt 0 hf.cross).congr_of_eventuallyEq ?_⟩
  · filter_upwards [hf.near] with x h using
      (L.hasFDerivAt.comp_hasDerivAt 0 h.hasDerivAt).differentiableAt
  filter_upwards [hf.near] with x h using (L.hasFDerivAt.comp_hasDerivAt 0 h.hasDerivAt).deriv

lemma Data2.total {K : Type} [Fintype K] {f : K → ℝ → ℝ → E} {d a b c : K → E}
    (h : ∀ k, Data2 (f k) (d k) (a k) (b k) (c k)) :
    Data2 (fun x y => ∑ k, f k x y) (∑ k, d k) (∑ k, a k) (∑ k, b k) (∑ k, c k) := by
  have hi := eventually_all.mpr (fun k => (h k).near)
  have hu (x : ℝ) (hx : ∀ k, DifferentiableAt ℝ (f k x) 0) :=
    HasDerivAt.fun_sum (u:=Finset.univ) (A:=fun k => f k x) (fun k _ => (hx k).hasDerivAt)
  refine ⟨Finset.sum_congr rfl (fun k _ => (h k).value),
    HasDerivAt.fun_sum (fun k _ => (h k).first),HasDerivAt.fun_sum (fun k _ => (h k).second),
    hi.mono (fun x h => (hu x h).differentiableAt),?_⟩
  exact (HasDerivAt.fun_sum (u:=Finset.univ) (fun k _ => (h k).cross)).congr_of_eventuallyEq
    (hi.mono fun x h => (hu x h).deriv)

end ChargeLimit.VectorLoop.FiniteDet
