import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral

noncomputable section
open Filter Topology MeasureTheory
namespace XuGap

/-!
Partial C¹ regularity along a real path. Both the value and the
velocity are jointly continuous at the point in question. No chart
or differentiable structure is placed on the spectators X.
-/

variable {X : Type*} [TopologicalSpace X] {p : ℝ × X}
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : ℝ × X → E}

def pathSpeed (f : ℝ × X → E) (p : ℝ × X) : E :=
  deriv (fun t => f (t,p.2)) p.1

structure PathC1 (f : ℝ × X → E) (p : ℝ × X) : Prop where
  value : ContinuousAt f p
  speed : ContinuousAt (pathSpeed f) p
  near : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ (fun t => f (t,q.2)) q.1

theorem PathC1.along (hf : PathC1 f p) :
    ∀ᶠ q in 𝓝 p, HasDerivAt (fun t => f (t,q.2)) (pathSpeed f q) q.1 :=
  hf.near.mono fun _ h => h.hasDerivAt

theorem PathC1.at_point (hf : PathC1 f p) :
    HasDerivAt (fun t => f (t,p.2)) (pathSpeed f p) p.1 :=
  hf.along.self_of_nhds

theorem pathC1_of_near {d : ℝ × X → E}
    (hf : ContinuousAt f p) (hd : ContinuousAt d p)
    (h : ∀ᶠ q in 𝓝 p, HasDerivAt (fun t => f (t,q.2)) (d q) q.1) : PathC1 f p :=
  ⟨hf,hd.congr (h.mono fun _ hq => hq.deriv.symm),
    h.mono fun _ hq => hq.differentiableAt⟩

theorem PathC1.congr (hf : PathC1 f p) (h : f =ᶠ[𝓝 p] g) : PathC1 g p := by
  apply pathC1_of_near (hf.value.congr h) hf.speed
  filter_upwards [hf.along,eventually_eventually_nhds.mpr h] with q hq he
  have hc : ContinuousAt (fun t : ℝ => (t,q.2)) q.1 :=
    continuousAt_id.prodMk_nhds continuousAt_const
  apply hq.congr_of_eventuallyEq
  exact (hc.eventually he).mono fun _ hh => hh.symm

theorem pathC1_const (v : E) : PathC1 (fun _ : ℝ × X => v) p :=
  pathC1_of_near (d := fun _ => 0) continuousAt_const continuousAt_const
    (Eventually.of_forall fun q => hasDerivAt_const q.1 v)

theorem pathC1_static {w : X → E} (hw : ContinuousAt w p.2) :
    PathC1 (fun q : ℝ × X => w q.2) p :=
  pathC1_of_near (d := fun _ => 0) (hw.comp continuousAt_snd) continuousAt_const
    (Eventually.of_forall fun q => hasDerivAt_const q.1 (w q.2))

theorem pathC1_time : PathC1 (fun q : ℝ × X => q.1) p :=
  pathC1_of_near (d := fun _ => 1) continuousAt_fst continuousAt_const
    (Eventually.of_forall fun q => hasDerivAt_id q.1)

theorem PathC1.add (hf : PathC1 f p) (hg : PathC1 g p) :
    PathC1 (fun q => f q + g q) p :=
  pathC1_of_near (hf.value.add hg.value) (hf.speed.add hg.speed)
    ((hf.along.and hg.along).mono fun _ h => h.1.add h.2)

theorem PathC1.sub (hf : PathC1 f p) (hg : PathC1 g p) :
    PathC1 (fun q => f q - g q) p :=
  pathC1_of_near (hf.value.sub hg.value) (hf.speed.sub hg.speed)
    ((hf.along.and hg.along).mono fun _ h => h.1.sub h.2)

theorem PathC1.neg (hf : PathC1 f p) : PathC1 (fun q => -f q) p :=
  pathC1_of_near hf.value.neg hf.speed.neg (hf.along.mono fun _ h => h.neg)

theorem PathC1.mul {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] {u v : ℝ × X → R}
    (hu : PathC1 u p) (hv : PathC1 v p) : PathC1 (fun q => u q * v q) p :=
  pathC1_of_near (hu.value.mul hv.value)
    ((hu.speed.mul hv.value).add (hu.value.mul hv.speed))
    ((hu.along.and hv.along).mono fun _ h => h.1.mul h.2)

theorem PathC1.smul {K : Type*} [NontriviallyNormedField K] [NormedAlgebra ℝ K]
    [NormedSpace K E] [IsScalarTower ℝ K E] {c : ℝ × X → K}
    (hc : PathC1 c p) (hf : PathC1 f p) : PathC1 (fun q => c q • f q) p :=
  pathC1_of_near (hc.value.smul hf.value)
    ((hc.value.smul hf.speed).add (hc.speed.smul hf.value))
    ((hc.along.and hf.along).mono fun _ h => h.1.smul h.2)

theorem PathC1.star [StarAddMonoid E] [ContinuousStar E] [StarModule ℝ E]
    (hf : PathC1 f p) : PathC1 (fun q => star (f q)) p :=
  pathC1_of_near hf.value.star hf.speed.star (hf.along.mono fun _ h => h.star)

theorem PathC1.post (hf : PathC1 f p) (L : E →L[ℝ] F) :
    PathC1 (fun q => L (f q)) p :=
  pathC1_of_near (L.continuous.continuousAt.comp hf.value)
    (L.continuous.continuousAt.comp hf.speed)
    (hf.along.mono fun q h => L.hasFDerivAt.comp_hasDerivAt q.1 h)

theorem PathC1.smooth {w : E → F} (hf : PathC1 f p) (h : ContDiffAt ℝ 1 w (f p)) :
    PathC1 (fun q => w (f q)) p := by
  have hd : ContinuousAt (fderiv ℝ w) (f p) :=
    (h.fderiv_right (m := 0) (by simp)).continuousAt
  have hs : ContinuousAt (fun q => fderiv ℝ w (f q) (pathSpeed f q)) p :=
    isBoundedBilinearMap_apply.continuous.continuousAt.comp ((hd.comp hf.value).prodMk_nhds hf.speed)
  apply pathC1_of_near (h.continuousAt.comp hf.value) hs
  filter_upwards [hf.along,hf.value.eventually (h.eventually (by simp))] with q hq h'
  exact (h'.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt _ hq

end XuGap

#print axioms XuGap.PathC1.along
#print axioms XuGap.PathC1.at_point
#print axioms XuGap.pathC1_of_near
#print axioms XuGap.PathC1.congr
#print axioms XuGap.pathC1_const
#print axioms XuGap.pathC1_static
#print axioms XuGap.pathC1_time
#print axioms XuGap.PathC1.add
#print axioms XuGap.PathC1.sub
#print axioms XuGap.PathC1.neg
#print axioms XuGap.PathC1.mul
#print axioms XuGap.PathC1.smul
#print axioms XuGap.PathC1.star
#print axioms XuGap.PathC1.post
#print axioms XuGap.PathC1.smooth
