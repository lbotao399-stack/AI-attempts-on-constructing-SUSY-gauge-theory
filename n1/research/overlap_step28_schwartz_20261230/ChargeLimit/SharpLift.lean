import ChargeLimit.SharpData

/-! Construction and uniqueness on compact profiles with heat in
(0,1]. The bound and the displacement law pass without any loss. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat
variable {D E : Type} [AddCommGroup D] [Module ℂ D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
open Ordered Tubes
variable {K : Flow E} {size : D → ℝ} {step : ℝ → Three → D → D}

namespace Model
variable (W : Model K size step) (B : Sharp size step)
    {e : ℝ} {f : Profile}

open Classical in
def read (e : ℝ) (f : Profile) : EndOp E :=
  if h : Scale e ∧ HasCompactSupport (⇑f) then (W.realize B h.1 h.2).choose else 0

lemma read_entry (he : Scale e) (hf : HasCompactSupport (⇑f)) (x y : D) :
    ⟪W.eval x,W.read B e f (W.eval y)⟫_ℂ = B.value e f x y := by
  rw [read,dif_pos ⟨he,hf⟩]
  exact (W.realize B he hf).choose_spec x y

lemma unique (he : Scale e) (hf : HasCompactSupport (⇑f)) {T : EndOp E}
    (ht : ∀ x y, ⟪W.eval x,T (W.eval y)⟫_ℂ = B.value e f x y) :
    T = W.read B e f :=
  W.toWords.determine fun x y => (ht x y).trans (W.read_entry B he hf x y).symm

lemma bound {R : ℝ} {N j : ℕ} {C : ℝ} (hb : ScalarBound size B.value R N j C) :
    LocalBound (W.read B) R N j C := by
  refine ⟨hb.1,fun e he f hf M hm hd => ?_⟩
  have hc := hb.1
  have hp := he.1
  apply (W.toWords.norm_iff (by positivity)).mpr
  intro x y
  rw [W.read_entry B he hf.compact]
  exact W.estimate hb he hf hm hd x y

include W in
lemma spatial_star {s : ℝ} (hs : 0 < s) (a : Three) :
    star (K.spatial s a) = K.spatial s (-a) := by
  have hp : Physical.point (-a).ofLp = -Physical.point a.ofLp := by
    change Physical.point (-a.ofLp) = _
    rw [eq_neg_iff_add_eq_zero,← Physical.point_add,neg_add_cancel,Physical.point_zero]
  change star (K.move s (Physical.point a.ofLp)) = K.move s (Physical.point (-a).ofLp)
  rw [W.reflect s hs,hp]

lemma sandwich (he : Scale e) (hf : HasCompactSupport (⇑f)) {s : ℝ}
    (hs : 0 < s) (a : Three) (x y : D) :
    ⟪W.eval x,K.sand s a (W.read B e f) (W.eval y)⟫_ℂ =
      B.value e f (step s (-a) x) (step s (-a) y) := by
  change ⟪W.eval x,K.spatial s a (W.read B e f (K.spatial s (-a) (W.eval y)))⟫_ℂ = _
  rw [← ContinuousLinearMap.adjoint_inner_left,← ContinuousLinearMap.star_eq_adjoint,
    W.spatial_star hs,W.move _ hs,W.move _ hs,W.read_entry B he hf]

def smeared : Smeared K where
  read := W.read B
  add e he f g hf hg := by
    apply W.toWords.determine
    intro x y
    have hh : HasCompactSupport (⇑(f+g)) := hf.add hg
    rw [add_apply,inner_add_right,W.read_entry B he hh,
      W.read_entry B he hf,W.read_entry B he hg,B.add _ he _ _ hf hg]
  scale e he c f hf := by
    apply W.toWords.determine
    intro x y
    have hh : HasCompactSupport (⇑(c • f)) := hf.comp_left (g:=fun z : ℂ => c • z) (smul_zero _)
    rw [smul_apply,inner_smul_right,W.read_entry B he hh,
      W.read_entry B he hf,B.scale _ he _ _ hf]
  bounds R hR := by
    obtain ⟨N,j,C,h⟩ := B.bounds R hR
    exact ⟨N,j,C,W.bound B h⟩
  move e s he hs h1 f hf a := by
    have ht : HasCompactSupport (⇑(translate a f)) := hf.comp_homeomorph (Homeomorph.subRight a)
    symm
    apply W.unique B ⟨add_pos he hs,h1⟩ ht
    intro x y
    rw [W.sandwich B ⟨he,by linarith⟩ hf hs,B.move e s he hs h1 f hf]

end Model
end ChargeLimit.Heat
