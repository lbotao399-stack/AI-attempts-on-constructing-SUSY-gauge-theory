import ResidualLaw.SeaWindowLaw

/-! Identify the two positions of an opposite line in the signed
plan. Both orders, all four flags and a possibly singular original
kernel are allowed. -/
noncomputable section
open Finset MeasureTheory Filter Topology
open scoped Matrix BigOperators
namespace XuGap
open OriginalMeasure ActualFiniteSU2OverlapU01 PositiveHistory
open OriginalMeasure.Occupied hiding heights
set_option maxHeartbeats 3800000
set_option maxRecDepth 6100
variable {Ω τ : Type*} [MeasurableSpace Ω] [DecidableEq τ]
    {s : ActualU1ResidualStage} {d : ℕ} {L θ : ℝ}

open Overlap.SeaMass
variable (D : SeaDraw s.reference Ω)
    (z : Ω → Fin (2*d) → s.reference.slots → ℂ)
    (k : Plan d → Ω → ℝ → Fin (2*d) → Fin (2*d) → Bool × Bool)
local notation "ν" => sea s.reference D.law D.links s.mass


def sea_opposite_line (p : Plan d) (ω : Ω) (i : Fin d) : Prop :=
  ∃ v u : Fin (2*d), (∀ X : Fin (2*d) → Fin (2*d) → ℂ,
    ‖entries d p id X i‖ = ‖X v u‖) ∧
    ((z ω v ᵥ* chir = -(z ω v) ∧ z ω u ᵥ* chir = z ω u) ∨
     (z ω u ᵥ* chir = -(z ω u) ∧ z ω v ᵥ* chir = z ω v))

theorem sea_opposite_read {n : ℕ} [NeZero n] {U : Config n} {β m : ℝ}
    (h : gaugeDensity β U ≠ 0) (c : ℝ) (hc : 0 ≤ c) (b : Bool × Bool)
    (v u : Slot n → ℂ) (hv : v ᵥ* chir = -v) (hu : u ᵥ* chir = u) :
    ‖readBin U m c b v u‖ ≤ ‖binPair U m c v u‖ := by
  have e : unitBin U c v u = 0 :=
    (unit_projected β U h c hc v u).trans (opposite_zero β U h c v u hv hu)
  rcases b with ⟨x,y⟩
  cases x <;> cases y <;> simp [readBin,e]

variable {κ P : ℝ} (hr : 0 < s.rho) (hk : 0 ≤ κ)
    (ω : Ω) (had : gaugeDensity s.reference.beta (D.links ω) ≠ 0)
    (hz : ∀ j, rowSize (z ω j) ≤ Real.sqrt s.reference.spacing * P)

include had hz hr in
theorem sea_scaled_cap (p : Plan d) (i : Fin d) :
    (∑ c ∈ heights (D.links ω), ‖flagged s D.links d z k p ω i c‖) ≤ P^2 / s.rho := by
  refine (flagged_cap s D.links d z k hr p ω had hz i).trans_eq ?_
  have a := s.reference.spacing_pos
  rw [mul_pow,Real.sq_sqrt a.le,ActualU1ResidualStage.mass]
  field_simp
  ring

include had hz hr hk in
theorem sea_inner_line (p : Plan d) (i : Fin d) (opp : sea_opposite_line z p ω i) :
    (∑ c ∈ heights (D.links ω) with c ≤ s.reference.spacing*κ,
      ‖flagged s D.links d z k p ω i c‖) ≤ (1-s.mass)*κ*(P^2 / s.rho^2) := by
  obtain ⟨v,u,e,o⟩ := opp
  have h (j l : Fin (2*d)) (hj : z ω j ᵥ* chir = -z ω j) (hl : z ω l ᵥ* chir = z ω l) :
      (∑ c ∈ heights (D.links ω) with c ≤ s.reference.spacing*κ,
        ‖binPair (D.links ω) s.mass c (z ω j) (z ω l)‖) ≤
        (1-s.mass)*κ*(P^2 / s.rho^2) :=
    sea_window_pointwise D (fun _ => z ω j) (fun _ => z ω l)
      (fun _ => hj) (fun _ => hl) hk (fun _ _ => hz j) (fun _ _ => hz l) hr ω had
  rcases o with o|o
  · refine le_trans ?_ (h v u o.1 o.2)
    refine sum_le_sum fun c hc => ?_
    rw [flagged,e]
    exact sea_opposite_read had _ (heights_nonneg _ (mem_filter.mp hc).1) _ _ _ o.1 o.2
  · refine le_trans ?_ (h u v o.1 o.2)
    refine sum_le_sum fun c hc => ?_
    rw [flagged,e,read_skew _ _ _ had (residual_mass_pos s hr),norm_neg]
    exact sea_opposite_read had _ (heights_nonneg _ (mem_filter.mp hc).1) _ _ _ o.1 o.2

#print axioms XuGap.sea_opposite_line
#print axioms XuGap.sea_opposite_read
#print axioms XuGap.sea_scaled_cap
#print axioms XuGap.sea_inner_line
end XuGap
