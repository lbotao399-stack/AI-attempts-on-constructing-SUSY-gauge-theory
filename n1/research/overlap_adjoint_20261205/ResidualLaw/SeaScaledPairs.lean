import ResidualLaw.SeaScale
import ResidualLaw.SeaSample

/-! Joint cells and measurable flags on the actual history.
Only bounds on the original two-slot insertions and deterministic
prices remain. There is no random inverse-row input. -/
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

structure SeaCells (s : ActualU1ResidualStage) (d : ℕ)
    (Ω τ : Type*) [MeasurableSpace Ω] [DecidableEq τ] extends SeaSample s d Ω τ where
  z' : Ω → Fin (2*d) → s.reference.slots → ℂ
  hz' : ∀ j, Measurable fun ω => z' ω j
  l : Fin (2*d) → Ω → Line s.reference.geometry.n
  eq : ∀ j ω, z ω j - z' ω j = (l j ω).row

variable (C : SeaCells s d Ω τ)
local notation "ν" => sea s.reference C.draw.law C.draw.links s.mass

def SeaCells.variation : Ω → ℝ :=
  flagError s C.draw.links d C.z C.z' C.k C.cell C.w C.t

structure SeaCells.Prices (P L θ : ℝ) (N : ℕ) : Prop where
  pos : 0 ≤ P
  rows : ∀ ω, gaugeDensity s.reference.beta (C.draw.links ω) ≠ 0 → ∀ j,
    rowSize (C.z ω j) ≤ Real.sqrt s.reference.spacing * P ∧
    rowSize (C.z' ω j) ≤ Real.sqrt s.reference.spacing * P
  weight : ∀ ω, gaugeDensity s.reference.beta (C.draw.links ω) ≠ 0 →
    ∀ p ∈ plans d, ∀ f ∈ Fintype.piFinset (fun _ : Fin d => heights (C.draw.links ω)),
      ‖C.w p ω f‖ ≤ P
  pair : ∀ j, (∫ ω, sea_original_pair s C.draw.links (C.l j) ω ∂C.draw.law) ≤
    P^2 * (L^(-((1/4:ℝ)*(sea_u θ N:ℝ))) + s.reference.spacing^(4/5:ℝ))

theorem SeaCells.nonneg (ω : Ω) : 0 ≤ C.variation ω :=
  sum_nonneg fun _ _ => norm_nonneg _

theorem SeaCells.scaled {P : ℝ} {N : ℕ} (hL : 1 < L) (hr : 0 < s.rho)
    (hr1 : s.rho ≤ 1) (ha : s.reference.spacing ≤ 1) (h : C.Prices P L θ N) :
    Integrable C.variation ν ∧
      (∫ ω, C.variation ω ∂ν) ≤
        sea_comparison_rate d P s.rho (sea_sharp_scale L θ s.reference.spacing N) := by
  let T := sea_sharp_scale L θ s.reference.spacing N
  have a := s.reference.spacing_pos
  have b := sea_sharp_spacing hL θ N a ha
  have u : 0 < T := a.trans_le b
  have p := h.pos
  have m := residual_mass_pos s hr
  rw [← sea_rate_identity s hr]
  refine sea_from_original_pairs s C.draw.law C.draw.links C.draw.measurable d C.z C.z'
    C.hz C.hz' C.k C.hk C.cell C.hc C.w C.hw C.t C.cover C.draw.original hr
    (mul_nonneg (Real.sqrt_nonneg _) p) p h.rows (fun _ => 3*P*T / Real.sqrt s.mass)
    (fun _ => by positivity) h.weight C.l C.eq (fun _ => 2*(Real.sqrt s.reference.spacing * P))
    (fun _ => P^2*T^2) ?_ ?_ ?_
  · intro j ω g
    rw [← C.eq]
    exact sea_size_difference _ _ (h.rows ω g j).1 (h.rows ω g j).2
  · exact fun j => (h.pair j).trans
      (mul_le_mul_of_nonneg_left (sea_sharp_square hL θ N a) (sq_nonneg _))
  · exact fun _ => sea_budget_squared a hr hr1 s.mass_le_one b P

#print axioms XuGap.SeaCells
#print axioms XuGap.SeaCells.variation
#print axioms XuGap.SeaCells.Prices
#print axioms XuGap.SeaCells.nonneg
#print axioms XuGap.SeaCells.scaled
end XuGap
