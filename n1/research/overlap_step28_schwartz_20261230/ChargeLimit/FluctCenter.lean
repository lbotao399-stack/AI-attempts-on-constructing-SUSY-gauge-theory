import ChargeLimit.AsymTheorem

/-! Intrinsic choice of a free-link center from the compact minimum, and independence of that choice on the controlled domain. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Fluctuation

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open Chart (Bounds)
open Chart.Coordinates (Control weighted)
open Forest (linkSq)
variable {V : GaugeField N} {F G : Links (Free N)}

open Asymptotic (Phase cost gaussianMass dim)
open Chart.Coordinates (classical)
variable {L : Bounds c} (T : Control L)

def center (V : GaugeField N) := TreeHaar.read (Optimum.minimize V).choose

lemma center_eq (V : GaugeField N) :
    fill V (center V) = Forest.reduce (Optimum.minimize V).choose := by
  have h := TreeHaar.fill_read (Optimum.minimize V).choose
  rw [(Optimum.minimize V).choose_spec.1] at h
  exact h

lemma identify (h : linkSq chord V < T.radius) :
    fill V (center V) = Control.point (classical L) V := by
  have hm := (Optimum.minimize V).choose_spec
  rw [center_eq]
  exact (T.minimizes_iff h hm.1).mp hm

lemma intrinsic (h : linkSq chord V < T.radius) {U : GaugeField (N*2)}
    (hm : Optimum.Minimizes V U) : TreeHaar.read U = center V := by
  have hi := (T.minimizes_iff h hm.1).mp hm
  rw [← identify T h] at hi
  rw [← TreeHaar.fill_read U,hm.1] at hi
  exact (TreeHaar.read_fill _ _).symm.trans ((congrArg TreeHaar.read hi).trans (TreeHaar.read_fill _ _))

lemma value (V : GaugeField N) : Tree.wilson (fill V (center V)) = Optimum.minimum V := by
  rw [center_eq,Forest.reduce_wilson]
  rfl

lemma unit (N : ℕ+) : fill (1:GaugeField N) (center 1) = 1 := by
  rw [center_eq,(Optimum.minimize (1:GaugeField N)).choose_spec.initial]

lemma cold (N : ℕ+) : Optimum.minimum (1:GaugeField N) = 0 := by
  rw [← value,unit,Optimum.cold]

end ChargeLimit.Fluctuation
