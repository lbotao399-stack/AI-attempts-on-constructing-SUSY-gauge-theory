import ChargeLimit.TreeHaarMean
import ChargeLimit.OptInvariant
import ChargeLimit.PushWilson

/-! The three weighted marks, the actual centered response and the signed numerator. -/
noncomputable section
open Paper MeasureTheory Set
open scoped Topology Classical
namespace ChargeLimit.TreeHaar
open Whitney (Bit root node lo hi)
open Forest (Anchored Fixed Branch lift reduce top)
open Haar (Edge Links law)
variable {N : ℕ+} {i j : Fin 4} {x : Lattice N} {b : Bit}
variable {U W : GaugeField (N*2)} {V : GaugeField N}

variable {F : Links (Free N)}

variable {G : Links (Child N)}

open Equation
variable {O : Mark N} {c : SU2 → ℝ} {β : ℝ}

lemma Invariant.weight (h : Invariant O) (w : Weight N) : Invariant (Equation.weight w O) := by
  intro U
  have hw : w.density (reduce U) = w.density U := w.invariant (lift U) U
  rw [Equation.weight,Equation.weight,hw,h U]

lemma Invariant.raw (h : Invariant O) (cut : Lattice N) (w : Weight N) :
    Invariant (Equation.raw cut w O) := by
  apply Invariant.weight
  intro U
  simp only [pairForm,Forest.product,h U]

lemma Invariant.loaded (h : Invariant O) (r : Bool) (cut : Lattice N) (w : Weight N)
    (e : Equation.Edge N) (a : Fin 3) : Invariant (Equation.loaded r cut w e a O) := by
  apply Invariant.raw
  intro U
  have hs : score r w e a (reduce U) = score r w e a U :=
    Optimum.score_anchored (Forest.anchor U) w r e a U
  simp only [force,Equation.kernel,Forest.product,h U,hs]

theorem response (hc : IsCutoff c) (v w : ℂ) (x : Lattice N) (α : Fin 4) :
    Invariant (Tree.response β hc v w x α) :=
  Optimum.same hc v w x α

theorem value (h : Tame O) (hi : Invariant O) (w : Weight N) (V : GaugeField N)
    (φ : Grassmann N →ₗ[ℂ] ℂ) :
    φ (Push.W w O V) = ∫ F, φ (weight w O (fill V F)) ∂law (Free N) :=
  fixed_mean (weight_tame w h) (hi.weight w) V φ

theorem gaussian (h : Tame O) (hi : Invariant O) (cut : Lattice N) (w : Weight N)
    (V : GaugeField N) (φ : Grassmann N →ₗ[ℂ] ℂ) :
    φ (Push.F cut w O V) = ∫ F, φ (raw cut w O (fill V F)) ∂law (Free N) :=
  fixed_mean (raw_tame cut w h) (hi.raw cut w) V φ

theorem load (h : Tame O) (hi : Invariant O) (r : Bool) (cut : Lattice N) (w : Weight N)
    (hw : Smooth fun U => (w.density U : ℂ)) (e : Equation.Edge N) (a : Fin 3)
    (V : GaugeField N) (φ : Grassmann N →ₗ[ℂ] ℂ) :
    φ (Push.P r cut w e a O V) = ∫ F, φ (loaded r cut w e a O (fill V F)) ∂law (Free N) :=
  fixed_mean (loaded_tame r cut e a hw h) (hi.loaded r cut w e a) V φ

theorem numerator (β : ℝ) (hc : IsCutoff c)
    (h : Tame (raw (opposite N) (wilsonFamily N β hc) O)) (hi : Invariant O) :
    latticeIntegral β c O =
      ∫ V, ∫ F, integrand (opposite N) (wilsonFamily N β hc) O (fill V F)
        ∂law (Free N) ∂gaugeMeasure N := by
  rw [Push.numerator β hc h,Push.integral]
  simp only [Push.F,fixed_mean h (hi.raw _ _),read_raw]

end ChargeLimit.TreeHaar
