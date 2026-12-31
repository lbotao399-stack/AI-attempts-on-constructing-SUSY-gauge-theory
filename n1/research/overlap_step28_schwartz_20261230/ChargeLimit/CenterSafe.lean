import ChargeLimit.CenterAdmitted
import ChargeLimit.CenterSpin

/-! Admissibility of each scalar overlap and differentiated overlap
entry multiplying a fixed external derivative, before summation. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Center
open Contact (C)
variable {N : ℕ+} {D M : FieldOp N} {A X : Grassmann N} {i j p q : Component N}

open Equation (Mark Edge)
variable {U : GaugeField (N*2)} {c : SU2 → ℝ} {β : ℝ} {x : Lattice N}

open scoped Matrix.Norms.L2Operator

lemma continuous_diff (r : Bool) (e : Edge N) (a : Fin 3) :
    ContinuousOn (diff r e a) {U | Regular (fermionLinks U)} :=
  (Equation.dirac_cont r (opposite N) e a).comp links_continuous.continuousOn fun _ h => h

lemma continuous_operator (N : ℕ+) :
    ContinuousOn (operator (N:=N)) {U | Regular (fermionLinks U)} :=
  (overlap_continuous (opposite N)).comp links_continuous.continuousOn fun _ h => h

def removed (p q : Component N) (X : Grassmann N) :=
  Paper.deriv p X * gluino q + (1/2:ℂ) • delta q (Paper.deriv p X)

variable {Y : Mark N}

lemma removed_admitted (h : Admitted Y) (p q : Component N) :
    Admitted fun U => removed p q (Y U) := by
  have h' := h.map (Paper.deriv p)
  exact (h'.map (LinearMap.mulRight ℂ (gluino q))).add ((h'.map (delta q)).scale (1/2))

lemma extra_admitted (h : Admitted Y) (r : Bool) (e : Edge N) (a : Fin 3) (i : Component N) :
    Admitted fun U => extra (diff r e a U) i (Y U) := by
  apply Admitted.map _ (append i)
  exact Admitted.sum _ fun p => Admitted.sum _ fun q =>
    (removed_admitted h p q).entry (continuous_diff r e a) p q

lemma linear_admitted (h : Admitted Y) (i : Component N) :
    Admitted fun U => linearCross (operator U) i (Y U) :=
  Admitted.sum _ fun q => (h.map (delta q)).entry (continuous_operator N) i q

lemma slot_tame (β : ℝ) (x : Lattice N) (α t : Fin 4) (a : Fin 3) :
    Tame (slot β x α t a) := by
  have h : Smooth (slot β x α t a) :=
    (Smooth.sum _ (fun i => Smooth.sum _ fun j =>
      (Clover.curvature_smooth (fineSite x) i j a).map
        (LinearMap.mulRight ℂ ((gamma i * gamma j) α t)))).map
          (LinearMap.mulLeft ℂ (β/2:ℂ))
  exact h.tame

end ChargeLimit.Center
