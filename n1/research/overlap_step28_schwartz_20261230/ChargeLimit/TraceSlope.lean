import ChargeLimit.TraceRate
import ChargeLimit.MatchContinuous

/-! Identify the leading coefficient by the actual finite-coupling differential, including the removable singularity. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator
namespace ChargeLimit.BoxLaw

open Chart (Index Bounds hessian action here read slot line)
open FreeHessian (I idx)
open LocalResponse (steps Damped Core Coarse cross lift)
open Force (Face faces visits)
open Brascamp.Mesh (Lower Potential Regular Smooth mean covariance cost Centered)
variable {N : ℕ+} {c : SU2 → ℝ} {β r a b t s κ p q K M : ℝ}
variable {i j : I N} {x y z : Index N} {X Y Z : Chart.Field N} {f : Face N}
variable {u v w : Flat N} {W : Chart.Field N} {δ : ℝ}
variable {L : Bounds c} {F G : Flat N → ℝ} {C : ℝ}
open Chart (Box)
open FreeHessian (readL)
open Laplace.Probe (diff)
open FreeHessian (stars)
open Brascamp.Mesh (partialAt)
variable {d e : Coarse N}
variable {c' : SU2 → ℝ} {T : Setup c'} {η : ℝ}
open Brascamp.Mesh (domain density total moment)
open Laplace.Probe (turns Spins)
variable {P Q : Chart.Field N → ℝ}
open Laplace.Probe (Jet)
variable {B D : ℝ}
open Brascamp.Mesh (measurable_domain mean_mono mean_scale mean_const)
open Laplace.Probe (residual residual_smooth residual_vanishes)
variable {m : ℕ}
open Chart (Fiber Free seed sq)
variable {A : Tree.Links N} {j₀ : Fin 3}
open Laplace.Probe (normalized normMass lnRate ln_eq)
open Fluctuation (rateShift shift)
open Saddle.Matching (wilsonAt signedAt)

lemma identified (T : Setup c) (hb : 0 < β) (hd : 0 < δ) {a : ℝ}
    (hh : ∀ {t : ℝ}, t ≠ 0 → |t| * area N ≤ δ →
      |rateShift β c (Tree.lift A) t - a| ≤ B * t^2) :
    a = actual β c N A A / 2 := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hl := (ht.pow 2).const_mul B
  have hs := ht.abs.mul_const (area N)
  rw [zero_pow (by decide),mul_zero] at hl
  rw [abs_zero,zero_mul] at hs
  refine tendsto_nhds_unique ?_ (T.variation hb (Tree.lifted A))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hl
  filter_upwards [self_mem_nhdsWithin,hs.eventually (gt_mem_nhds hd)] with t h₀ he
  rw [Real.norm_eq_abs]
  exact hh h₀ (le_of_lt he)

structure Slope (r β : ℝ) (c : SU2 → ℝ) (N : ℕ+) (δ B : ℝ) : Prop where
  reads : ∀ {A : Tree.Links N}, SmallProbe A → leading r β c A = actual β c N A A / 2
  positive : ∀ {A : Tree.Links N} {t : ℝ}, SmallProbe A → |t| * area N ≤ δ →
    1/2 ≤ normalized β c (Tree.lift A t)
  estimate : ∀ {A : Tree.Links N} {t : ℝ}, SmallProbe A → |t| * area N ≤ δ →
    |wilsonAt β c A t - wilsonAt β c A 0| ≤ B * area N^4 * t^2

theorem Setup.slope (T : Setup c) :
    ∃ C δ B : ℝ, 0 < C ∧ 0 < δ ∧ 0 < B ∧
    ∀ {N : ℕ+} {β : ℝ}, Band C N β → 1 ≤ β ∧ Slope T.r β c N δ B := by
  obtain ⟨C,δ,B,hC,hδ,hB,h⟩ := T.rate_control
  refine ⟨C,δ,B,hC,hδ,hB,?_⟩
  intro N β hb
  obtain ⟨hp,hg⟩ := h hb
  have hp' := zero_lt_one.trans_le hp
  have hr {A : Tree.Links N} (ha : SmallProbe A) : leading T.r β c A = actual β c N A A / 2 :=
    identified T hp' hδ (fun ht he => (hg ha ht he).2)
  refine ⟨hp,hr,?_,?_⟩
  · intro A t ha he
    by_cases ht : t = 0
    · rw [ht,(Tree.lifted A).cold,normalized,Laplace.Probe.norm_zero,
        div_self (Laplace.positive _ T.profile.valid N).ne']
      norm_num
    exact (hg ha ht he).1
  intro A t ha he
  by_cases ht : t = 0
  · simp [ht]
  rw [wilsonAt,wilsonAt,if_neg ht,if_pos rfl,← T.diagonal hp',← hr ha]
  exact (hg ha ht he).2

end ChargeLimit.BoxLaw
