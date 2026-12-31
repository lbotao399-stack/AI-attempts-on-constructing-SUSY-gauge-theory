import ChargeLimit.PushCarries
import ChargeLimit.EquationLink

/-! Push both oriented fine force marks through the common conditional mean,
keeping the turnField fixed on the right at its actual root. -/

noncomputable section
open Paper MeasureTheory Filter Set Module
open scoped Topology
namespace ChargeLimit.Push
open Equation
variable {N : ℕ+} {r : Bool} {e : Edge N} {a : Fin 3}

variable {cut : Lattice N} {w : Weight N} {O A B : Mark N}
variable {R S : GaugeField N → Grassmann N} {c : SU2 → ℝ} {β : ℝ}

lemma Carries.after (h : Carries cut w O A R) (Y : Grassmann N) :
    Carries cut w O (fun U => A U * Y) (fun V => R V * Y) := by
  let L := LinearMap.mulRight ℂ Y
  have m : raw cut w (fun U => O U * (A U * Y)) =
      fun U => L (raw cut w (fun U => O U * A U) U) := by
    funext U
    simp only [L,LinearMap.mulRight_apply,raw,weight,smul_mul_assoc,mul_assoc]
  constructor
  · rw [m]; exact h.tame.map L
  intro V
  rw [F,m,mean_map h.tame,← h.value]
  rfl

lemma force (hw : Smooth fun U => (w.density U : ℂ)) (h : Tame O) (r : Bool)
    (cut : Lattice N) (e : Edge N) (a : Fin 3) :
    Carries cut w O (Equation.force r cut w e a) (P r cut w e a O) :=
  ⟨loaded_tame r cut e a hw h,fun _ => rfl⟩

def direction (r : Bool) (cut : Lattice N) (w : Weight N) (O : Mark N)
    (x : Lattice N) (α : Fin 4) : Coarse N := fun V =>
  ∑ i, ∑ a, Clover.ori r • (-P r cut w (coarse r x i) a O V * turnField x α i a)

def gauge (cut : Lattice N) (w : Weight N) (O : Mark N)
    (x : Lattice N) (α : Fin 4) : Coarse N := fun V =>
  (1/2:ℂ) • (direction false cut w O x α V + direction true cut w O x α V)

theorem oriented (h : Tame O) (r : Bool) (β : ℝ) (hc : IsCutoff c)
    (x : Lattice N) (α : Fin 4) :
    Carries (opposite N) (wilsonFamily N β hc) O (source r β hc x α)
      (direction r (opposite N) (wilsonFamily N β hc) O x α) :=
  Carries.sum fun i => Carries.sum fun a =>
    ((force (w:=wilsonFamily N β hc) (wilson_smooth β hc) h r (opposite N)
      (coarse r x i) a).neg.after (turnField x α i a)).linear (Clover.ori r)

theorem gauge_row (h : Tame O) (β : ℝ) (hc : IsCutoff c) (x : Lattice N) (α : Fin 4) :
    Carries (opposite N) (wilsonFamily N β hc) O (linkRow β hc x α)
      (gauge (opposite N) (wilsonFamily N β hc) O x α) :=
  ((oriented h false β hc x α).plus (oriented h true β hc x α)).linear (1/2)

end ChargeLimit.Push
