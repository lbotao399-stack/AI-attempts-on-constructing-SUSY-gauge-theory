import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Local derivatives along a continuous one-parameter action

The ambient space need not be a vector space. Only the paths
are differentiated. Derivative continuity is with respect to
the original base point.
-/

noncomputable section
open Filter
open scoped Topology
namespace XuGap.Measured

structure LinkFlow (Ω : Type) [TopologicalSpace Ω] where
  move : ℝ → Ω → Ω
  zero : ∀ x, move 0 x = x
  shift : ∀ s t x, move (s+t) x = move s (move t x)
  path : ∀ x, Continuous fun t => move t x

variable {Ω : Type} [TopologicalSpace Ω] (T : LinkFlow Ω)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Ω → E)

def velocity (x : Ω) := deriv (fun t => f (T.move t x)) 0

def Along (x : Ω) : Prop := ContinuousAt f x ∧ ContinuousAt (velocity T f) x ∧
  ∀ᶠ y in 𝓝 x, HasDerivAt (fun t => f (T.move t y)) (velocity T f y) 0

variable {T f} {x : Ω}

theorem along_of_field {d : Ω → E} (hc : ContinuousAt f x) (hd : ContinuousAt d x)
    (h : ∀ᶠ y in 𝓝 x, HasDerivAt (fun t => f (T.move t y)) (d y) 0) :
    Along T f x := by
  have he : velocity T f =ᶠ[𝓝 x] d := h.mono fun y hy => hy.deriv
  refine ⟨hc,hd.congr he.symm,?_⟩
  filter_upwards [h,he] with y hy e
  rwa [e]

theorem along_const (v : E) : Along T (fun _ => v) x :=
  along_of_field (d := fun _ => 0) continuousAt_const continuousAt_const
    (Eventually.of_forall fun _ => hasDerivAt_const _ _)

theorem Along.at_zero (h : Along T f x) :
    HasDerivAt (fun t => f (T.move t x)) (velocity T f x) 0 :=
  h.2.2.self_of_nhds

theorem along_time (h : ∀ y, Along T f y) (t : ℝ) (y : Ω) :
    HasDerivAt (fun s => f (T.move s y)) (velocity T f (T.move t y)) t := by
  have hp : HasDerivAt (fun s => s-t) 1 t := (hasDerivAt_id' t).sub_const t
  have hk : HasDerivAt (fun s => f (T.move s (T.move t y)))
      (velocity T f (T.move t y)) (t-t) := by
    rw [sub_self]
    exact (h _).at_zero
  have hm := hk.scomp_of_eq t hp rfl
  simpa only [Function.comp_def,← T.shift,sub_add_cancel,one_smul] using hm

theorem along_congr {g : Ω → E} (h : Along T f x) (he : f =ᶠ[𝓝 x] g) : Along T g x := by
  apply along_of_field (h.1.congr he) h.2.1
  filter_upwards [h.2.2,eventually_eventually_nhds.mpr he] with y hy hne
  apply hy.congr_of_eventuallyEq
  have ht : Tendsto (fun t => T.move t y) (𝓝 0) (𝓝 y) := by
    simpa only [ContinuousAt,T.zero] using (T.path y).continuousAt (x := 0)
  exact ht.eventually (hne.mono fun z hz => hz.symm)

#print axioms XuGap.Measured.LinkFlow
#print axioms XuGap.Measured.velocity
#print axioms XuGap.Measured.Along
#print axioms XuGap.Measured.along_of_field
#print axioms XuGap.Measured.along_const
#print axioms XuGap.Measured.Along.at_zero
#print axioms XuGap.Measured.along_time
#print axioms XuGap.Measured.along_congr

end XuGap.Measured
