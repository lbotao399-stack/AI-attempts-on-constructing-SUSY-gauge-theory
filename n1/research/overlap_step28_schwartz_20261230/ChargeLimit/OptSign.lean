import ChargeLimit.OptReadings
import ChargeLimit.OptDetect

/-! Both chiralities distinguish the gauge sign on every actual family of global maximizers. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Optimum
open Tree (Mat Vec Tangent Links block kinetic effective)
variable {N : ℕ+} {i j : Fin 4} {x : Lattice N} {l : Filter ℝ}

variable {U V : ℝ → GaugeField N} {A B : Links N} {u : ℝ → GaugeField (N*2)} {D : Links (N*2)}

variable {P : GaugeField N} {R S : GaugeField (N*2)} {c : SU2 → ℝ} {β : ℝ}

variable (K : Force.Collar c)

open Dispersion (projected output phase angle)

theorem modes (k : Tangent U A) (hb : Large K β)
    (h : ∀ t, Maximizes β c (U t) (u t)) (n : Fin 4 → ℤ) (χ : Bool)
    {t : ℂ} (ht : t ≠ 0) (v w : ℂ) (x : Lattice N) (a : Fin 3) (s b : Fin 4) :
    HasDerivAt (fun q => projected β K.valid (phase (angle N n)) χ v w x a (u q) s b)
      (output K β (phase (angle N n)) χ t v w A x a s b) 0 := by
  have he := Dispersion.equations K k (feasible K k hb h) hb.positive.ne' hb.factor
    (automatic_rate K hb.positive.ne' (maximizer K hb k h)) n χ ht v w x a s b
  simpa only [projected,rooted,same] using he

def stripe (N : ℕ+) := Tree.lift (Tree.stripeField N)

theorem signed (hn : 1 < N.val) (hb : Large K β) :
    ∃ x : Lattice N, ∀ (χ : Bool) (n : Fin 4 → ℤ) (t w : ℂ), t ≠ 0 →
      ∃ s b : Fin 4, ∀ u : ℝ → GaugeField (N*2), (∀ q, Maximizes β c (stripe N q) (u q)) →
        HasDerivAt (fun q => projected β K.valid (phase (angle N n)) χ 1 w x 0 (u q) s b)
          (output K β (phase (angle N n)) χ t 1 w (Tree.stripeField N) x 0 s b) 0 ∧
        ¬HasDerivAt (fun q => projected β K.valid (phase (angle N n)) χ 1 w x 0 (u q) s b)
          (output K β (phase (angle N n)) χ t (-1) w (Tree.stripeField N) x 0 s b) 0 := by
  obtain ⟨x,hx⟩ := sign_visible K hn hb
  refine ⟨x,fun χ n t w ht => ?_⟩
  have he := hx χ (phase (angle N n)) t w ht
  obtain ⟨s,b,hne⟩ := not_forall.mp (mt Matrix.ext he) |>.imp fun _ h => not_forall.mp h
  refine ⟨s,b,fun u h => ?_⟩
  have hd := modes K (Tree.lifted (Tree.stripeField N)) hb h n χ ht 1 w x 0 s b
  exact ⟨hd,fun he => hne (hd.unique he)⟩

theorem witnesses (β : ℝ) (hc : IsCutoff c) (N : ℕ+) :
    ∃ u : ℝ → GaugeField (N*2), ∀ q, Maximizes β c (stripe N q) (u q) := by
  choose u h using fun q => maximize β hc (stripe N q)
  exact ⟨u,h⟩

end ChargeLimit.Optimum
