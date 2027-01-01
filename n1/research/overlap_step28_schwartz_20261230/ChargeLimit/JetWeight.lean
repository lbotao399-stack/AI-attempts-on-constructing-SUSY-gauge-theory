import ChargeLimit.JetStrip

/-! The three scalar product and chain rules for a moving Gibbs integrand. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.ThermalJet

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open LocalHaar (Space put get)
open Chart (diag hessian)
variable {x : Links E} {u : Space E} {A q : Links E → ℝ} {a t M : ℝ}

open scoped ContDiff
open Chart (line first second hessian)
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {f : ℝ × X → ℝ} {p : ℝ × X} {n : ℕ}

open LocalHaar (Env entry)
open Asymptotic (size dim)
variable {F Q : ℝ × Links E → ℝ}

variable {d q₀ : ℕ → ℝ → ℝ} {B : ℝ}

structure Tower (f : ℕ → ℝ → ℝ) (t : ℝ) : Prop where
  a : HasDerivAt (f 0) (f 1 t) t
  b : HasDerivAt (f 1) (f 2 t) t
  c : HasDerivAt (f 2) (f 3 t) t

def w0 (d q : ℕ → ℝ → ℝ) (t : ℝ) := q 0 t * Real.exp (d 0 t)

def w1 (d q : ℕ → ℝ → ℝ) (t : ℝ) := (q 1 t + q 0 t * d 1 t) * Real.exp (d 0 t)

def w2 (d q : ℕ → ℝ → ℝ) (t : ℝ) :=
  (q 2 t + 2*q 1 t*d 1 t + q 0 t*d 2 t + q 0 t*d 1 t^2) * Real.exp (d 0 t)

def w3 (d q : ℕ → ℝ → ℝ) (t : ℝ) :=
  (q 3 t + 3*q 2 t*d 1 t + 3*q 1 t*d 2 t + 3*q 1 t*d 1 t^2 +
    q 0 t*d 3 t + 3*q 0 t*d 1 t*d 2 t + q 0 t*d 1 t^3) * Real.exp (d 0 t)

lemma w01 (hd : Tower d t) (hq : Tower q₀ t) :
    HasDerivAt (w0 d q₀) (w1 d q₀ t) t := by
  convert! hq.a.mul hd.a.exp using 1
  unfold w1
  ring

lemma w12 (hd : Tower d t) (hq : Tower q₀ t) :
    HasDerivAt (w1 d q₀) (w2 d q₀ t) t := by
  convert! (hq.b.add (hq.a.mul hd.b)).mul hd.a.exp using 1
  simp only [w2,Pi.add_apply,Pi.mul_apply]
  ring

lemma w23 (hd : Tower d t) (hq : Tower q₀ t) :
    HasDerivAt (w2 d q₀) (w3 d q₀ t) t := by
  have h := (((hq.c.add ((hq.b.const_mul 2).mul hd.b)).add
    (hq.a.mul hd.c)).add (hq.a.mul (hd.b.pow 2))).mul hd.a.exp
  convert! h using 1
  simp only [w3,Pi.add_apply,Pi.mul_apply,Pi.pow_apply]
  ring

end ChargeLimit.ThermalJet
