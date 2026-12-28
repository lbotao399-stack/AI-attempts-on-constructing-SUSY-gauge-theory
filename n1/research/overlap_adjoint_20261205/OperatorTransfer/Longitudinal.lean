import PairBounds
import ShellFactors

/-!
# The two longitudinal parts of the cubic estimate

A derivative multiplies the tested momenta by their own physical
width. For the opposite ray the width has no extra energy factor.
-/
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Continuum

set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}
    {r c e : ℝ}
local notation "OpH" => H →L[ℂ] H


open Compose UniformGradient
variable {g : Generators m} {φ : Grading s} {z : Z} {v : ℂ} {I : Finset UniformGradient.Chart}
    {ρ u M R : ℝ} {d : ℕ} {W : ℕ → Ops D}


open SpatialInsertion
variable {t b : ℝ} {y : Z} {Λ : Type*} {P : PointFamily m Λ} {q : Charges g P.grade}

omit [CompleteSpace H] in
theorem orders_at_width (he : 0 < e) (hb : 0 < b) {Q U A B Y : OpH}
    (hq : ‖Q‖ ≤ 2*√e) (hu : ‖U‖ ≤ 2*√e)
    (hm : Q*U + U*Q = (2:ℂ) • Y) (eq : Y*A - A*Y = (b:ℂ) • B) :
    b*‖B‖ ≤ 2*√e*(‖Q*A-A*Q‖+‖U*A-A*U‖) := by
  have h : e*(b/e) = b := mul_div_cancel₀ _ he.ne'
  have a := two_orders he (div_pos hb he) hq hu hm ⟨rfl,rfl⟩
    (B := B) (A := A) (by rw [h]; exact eq)
  rwa [h] at a

theorem ray_slot (g : Generators m) (hd : det z (perp z) = 1)
    (he : 0 < e) (ht : 0 < t) (f : CompactTransfer) (Y : OpH)
    (i : Fin 4) (eq : ∀ k, rayCoordinate y k = b * (zoom hd he ht k) i) :
    let X := operatorTest m e (pullTest (zoom hd he ht) f) Y
    cutDirection g he.le y * X - X * cutDirection g he.le y =
      (b:ℂ) • operatorTest m e (pullTest (zoom hd he ht) (weightedTest f (slot i))) Y := by
  dsimp only
  apply smul_right_injective (OpH) Complex.I_ne_zero
  dsimp only
  rw [← cut_partial,transfer_derivative g he,← transfer_line m e Y,
    ← map_smul (transferLine m e Y) (b:ℂ)]
  apply congrArg (fun x => Complex.I • transferLine m e Y x)
  funext k
  change f.f (zoom hd he ht k) * ↑(rayCoordinate y k) =
    (b:ℂ) * (f.f (zoom hd he ht k) * ↑((zoom hd he ht k) i))
  rw [eq,Complex.ofReal_mul]
  ring

theorem positive_patch {hd : det z (perp z) = 1} {B : ℝ → H →L[ℂ] H}
    (h : pairPatch q hd hd 2 B) (f : CompactTransfer) :
    cubicPatch m hd B (weightedTest f (slot 0)) := by
  obtain ⟨C,_,hc⟩ := h f
  refine ⟨4*C,fun e he t ht => ?_⟩
  let S := rayAlgebra q.physical hd
  have h₀ := he.1
  have h₁ := ht.1
  have hw : 0 < e*t^5 := by positivity
  obtain ⟨hq,hu⟩ := S.op_norm q.cut h₀.le 0
  have w := ray_slot g hd h₀ h₁ f (B e) 0 (y := z) (b := e*t^5)
    (fun k => (zoom_slots hd h₀ h₁ k).1)
  obtain ⟨a,c⟩ := hc e he t ht
  apply le_of_mul_le_mul_left _ hw
  refine (orders_at_width h₀ hw hq hu (cut_momentum q hd h₀.le) w).trans
    ((mul_le_mul_of_nonneg_left (add_le_add a c) (by positivity)).trans_eq ?_)
  calc
    _ = 4*C*e^3*(√e)^2*t^6 := by ring
    _ = _ := by rw [Real.sq_sqrt h₀.le]; ring

theorem negative_patch {hd : det z (perp z) = 1} {B : ℝ → H →L[ℂ] H}
    (h : pairPatch q hd (companion_det hd) 1 B) (f : CompactTransfer) :
    cubicPatch m hd B (weightedTest f (slot 3)) := by
  obtain ⟨C,hC,hc⟩ := h f
  refine ⟨4*C,fun e he t ht => ?_⟩
  let S := rayAlgebra q.physical (companion_det hd)
  have h₀ := he.1
  have h₁ := ht.1
  have hw : 0 < t^4 := by positivity
  obtain ⟨hq,hu⟩ := S.op_norm q.cut h₀.le 0
  have w := ray_slot g hd h₀ h₁ f (B e) 3 (y := perp z) (b := t^4)
    (fun k => (zoom_slots hd h₀ h₁ k).2.2.2)
  obtain ⟨a,c⟩ := hc e he t ht
  apply le_of_mul_le_mul_left _ hw
  refine (orders_at_width h₀ hw hq hu (cut_momentum q (companion_det hd) h₀.le) w).trans
    ((mul_le_mul_of_nonneg_left (add_le_add a c) (by positivity)).trans ?_)
  calc
    _ = 4*C*e^2*(√e)^2*t^6 := by ring
    _ = t^4 * (4*C*e^3*t) * t := by rw [Real.sq_sqrt h₀.le]; ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ht.2

#print axioms XuGap.EnergyUnits.orders_at_width
#print axioms XuGap.EnergyUnits.ray_slot
#print axioms XuGap.EnergyUnits.positive_patch
#print axioms XuGap.EnergyUnits.negative_patch
end EnergyUnits
end XuGap
