import ChargeLimit.VolumeLimit

/-! Simultaneous ordered coordinates for an arbitrary finite product of the actual SU(2) links. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.LocalHaar

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open Tree (Vec Mat)
open Chart (link)
open Chart.Coordinates (log ambient)
abbrev Space (E : Type) := E → Vec
abbrev Env (E : Type) := E → Mat

variable {x y : Links E} {u v : Space E} {a b d : ℝ}

def put (u : Space E) : Links E := fun e => link (u e)

def get (g : Links E) : Space E := fun e => log (g e)

@[simp] lemma put_zero (E : Type) [Fintype E] : put (0:Space E) = 1 := by
  ext e
  simp [put]

@[simp] lemma get_one (E : Type) [Fintype E] : get (1:Links E) = 0 := by
  funext e
  simp [get]

lemma put_cont (E : Type) [Fintype E] : Continuous (put (E:=E)) :=
  continuous_pi fun e => Chart.Coordinates.link_continuous.comp (continuous_apply e)

lemma get_cont (E : Type) [Fintype E] : ContinuousAt (get (E:=E)) 1 :=
  continuousAt_pi.mpr fun e => Chart.Coordinates.continuous.comp
    (f:=fun g : Links E => g e) (x:=(1:Links E)) (continuous_apply e).continuousAt

lemma left (E : Type) [Fintype E] : ∀ᶠ u : Space E in 𝓝 0, get (put u) = u := by
  have h : ∀ᶠ u : Space E in 𝓝 0, ∀ e, log (link (u e)) = u e :=
    eventually_all.mpr fun e => ((continuous_apply e).tendsto (0:Space E)).eventually
      Chart.Coordinates.read_link
  exact h.mono fun _ he => funext he

lemma right (E : Type) [Fintype E] : ∀ᶠ g : Links E in 𝓝 1, put (get g) = g := by
  have h : ∀ᶠ g : Links E in 𝓝 1, ∀ e, link (log (g e)) = g e :=
    eventually_all.mpr fun e => ((continuous_apply e).tendsto (1:Links E)).eventually
      Chart.Coordinates.link_read
  exact h.mono fun _ he => funext he

end ChargeLimit.LocalHaar
