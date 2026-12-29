import ResidualLaw.SeaDraw

/-! One labeled physical sample on product Haar with auxiliary draws.
The flags and multiplier can depend on the whole history. -/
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

structure SeaSample (s : ActualU1ResidualStage) (d : ℕ)
    (Ω τ : Type*) [MeasurableSpace Ω] [DecidableEq τ] where
  draw : SeaDraw s.reference Ω
  z : Ω → Fin (2*d) → s.reference.slots → ℂ
  hz : ∀ j, Measurable fun ω => z ω j
  k : Plan d → Ω → ℝ → Fin (2*d) → Fin (2*d) → Bool × Bool
  hk : ∀ p i j (a : Ω → ℝ), Measurable a →
    Measurable fun ω => k p ω (a ω) i j
  cell : Plan d → Ω → (Fin d → ℝ) → τ
  hc : ∀ p q (f g : Ω → Fin d → ℝ), Measurable f → Measurable g →
    MeasurableSet {ω | cell p ω (f ω) = cell q ω (g ω)}
  w : Plan d → Ω → (Fin d → ℝ) → ℂ
  hw : ∀ p (f : Ω → Fin d → ℝ), Measurable f →
    Measurable fun ω => w p ω (f ω)
  t : Ω → Finset τ
  cover : ∀ ω, gaugeDensity s.reference.beta (draw.links ω) ≠ 0 →
    ∀ p ∈ plans d, ∀ f ∈ Fintype.piFinset (fun _ : Fin d => heights (draw.links ω)),
      cell p ω f ∈ t ω

variable (C : SeaSample s d Ω τ)
local notation "ν" => sea s.reference C.draw.law C.draw.links s.mass

def SeaSample.value (ω : Ω) :=
  ∑ b ∈ C.t ω, ‖∑ p ∈ plans d,
    ∑ f ∈ Fintype.piFinset (fun _ : Fin d => heights (C.draw.links ω)) with C.cell p ω f = b,
      C.w p ω f * (∏ i, flagged s C.draw.links d C.z C.k p ω i (f i))‖

theorem SeaSample.nonneg (ω : Ω) : 0 ≤ C.value ω :=
  sum_nonneg fun _ _ => norm_nonneg _

theorem SeaSample.zero_flag (p : Plan d) (ω : Ω) (i : Fin d) (c : ℝ) :
    flagged s C.draw.links d (fun _ _ => 0) C.k p ω i c = 0 := by
  obtain ⟨v,u,h⟩ := positions d p id i
  rcases h with h|h <;> simp [flagged,h,readBin,binPair,rawPair,unitBin]

theorem SeaSample.borel (hd : 0 < d) : AEStronglyMeasurable C.value ν := by
  have h := sea_flag_error_borel s C.draw.law C.draw.links C.draw.measurable d
    C.z (fun _ _ => 0) C.hz (fun _ => measurable_const) C.k C.hk C.cell C.hc C.w C.hw C.t C.cover
  refine h.congr (Eventually.of_forall fun ω => ?_)
  simp only [flagError,variation,binDelta,Function.comp_apply,C.zero_flag,
    prod_const,card_univ,Fintype.card_fin,zero_pow hd.ne',sub_zero,SeaSample.value]

#print axioms XuGap.SeaSample
#print axioms XuGap.SeaSample.value
#print axioms XuGap.SeaSample.nonneg
#print axioms XuGap.SeaSample.zero_flag
#print axioms XuGap.SeaSample.borel
end XuGap
