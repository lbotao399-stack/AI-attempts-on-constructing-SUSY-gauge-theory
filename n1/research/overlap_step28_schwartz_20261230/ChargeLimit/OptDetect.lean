import ChargeLimit.OptMaximum
import ChargeLimit.ModeResponse
import ChargeLimit.ScoreStripe

/-! A nonzero measured gauge lane survives each opposite chiral projection at a common stripe site. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Optimum
open Tree (Mat Vec Tangent Links block kinetic effective)
variable {N : ℕ+} {i j : Fin 4} {x : Lattice N} {l : Filter ℝ}

variable {U V : ℝ → GaugeField N} {A B : Links N} {u : ℝ → GaugeField (N*2)} {D : Links (N*2)}

variable {P : GaugeField N} {R S : GaugeField (N*2)} {c : SU2 → ℝ} {β : ℝ}

variable (K : Force.Collar c)

open Dispersion (link reading color Phase)
open Cube (proj)

lemma projected_ne (c : Bool) {g : Fin 4 → Fin 3 → ℝ} {a : Fin 3} (h : g i a ≠ 0) :
    proj c * Channel.slash (Dispersion.forceVector g a) ≠ 0 := by
  let p := Adapter.lane g a
  have hp : p ≠ 0 := fun e => h (congrArg (fun q : Space => q i) e)
  change proj c * Born.slash p ≠ 0
  intro hz
  have he := congrArg (fun B : Cube.Mat => B * Born.slash p) hz
  rw [Matrix.mul_assoc,Born.slash_square,Matrix.mul_smul,Matrix.mul_one,Matrix.zero_mul] at he
  exact Cube.proj_ne c ((smul_eq_zero.mp he).resolve_left (Born.radius_ne hp))

theorem detected (hn : 1 < N.val) (hb : Large K β) :
    ∃ x : Lattice N, ∀ (χ : Bool) (z : Phase) (t : ℂ), t ≠ 0 →
      reading χ t Channel.gauge z (color (Tree.field (Tree.stripeField N) x) 0)
        (link K β (Tree.stripeField N) x 0) ≠ 0 := by
  obtain ⟨i,x,hi⟩ := Tree.work_ne (Tree.stripe_transverse N) (Tree.stripe_active hn)
  refine ⟨x,fun χ z t ht => ?_⟩
  rw [← Dispersion.gauge_reading χ ht (Dispersion.alternating _ _ _),Dispersion.slide,
    Matrix.mul_assoc,Cube.proj_square,← Dispersion.slide]
  exact projected_ne χ (i:=i) (a:=0)
    (g:=fun j d => Tree.factor K β * Tree.symmetricForce (Tree.stripeField N d) j x)
    (by simp [Tree.stripeField,hb.factor.ne',hi])

theorem sign_visible (hn : 1 < N.val) (hb : Large K β) :
    ∃ x : Lattice N, ∀ (χ : Bool) (z : Phase) (t w : ℂ), t ≠ 0 →
      Dispersion.output K β z χ t 1 w (Tree.stripeField N) x 0 ≠
        Dispersion.output K β z χ t (-1) w (Tree.stripeField N) x 0 := by
  obtain ⟨x,hx⟩ := detected K hn hb
  refine ⟨x,fun χ z t w ht he => ?_⟩
  have hh := sub_eq_zero.mpr (add_right_cancel (show _ + _ = _ + _ from he))
  rw [← sub_smul] at hh
  exact hx χ z t ht ((smul_eq_zero.mp hh).resolve_left (by norm_num))

end ChargeLimit.Optimum
