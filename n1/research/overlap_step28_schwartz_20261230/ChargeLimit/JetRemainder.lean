import ChargeLimit.JetDamping
import ChargeLimit.JetTaylorBound

/-! A pointwise Taylor bound uniform in inverse temperature on either side of zero. -/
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

lemma Moving.remainder (h : Moving F Q κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in 𝓝 0, ∀ β, 0 < β → ∀ x,
      |raw F Q β t x - raw F Q β 0 x - t*oneTerm F Q β x - t^2*twoTerm F Q β x| ≤
        C * gaussian (κ/2) β x * |t|^3 := by
  obtain ⟨C,hc,hd⟩ := h.damping
  obtain ⟨r,hr,he⟩ := nhds_basis_closedBall.mem_iff.mp
    (hd.and (h.phase.tower.and h.amp.tower))
  refine ⟨C,hc,?_⟩
  filter_upwards [closedBall_mem_nhds (0:ℝ) hr] with t ht
  rw [mem_closedBall,Real.dist_eq,sub_zero] at ht
  intro β hb x
  rw [raw_eq,raw_eq,oneTerm,twoTerm]
  apply ThermalJet.remainder (l:=w3 (exponent F β x) (eval Q x))
  intro s hs
  obtain ⟨hm,hf,hq⟩ := he (show s ∈ closedBall (0:ℝ) r by
    rw [mem_closedBall,Real.dist_eq,sub_zero]; exact hs.trans ht)
  have hv : Tower (exponent F β x) s := (hf x).mul (-β)
  exact ⟨w01 hv (hq x),w12 hv (hq x),w23 hv (hq x),hm β hb x⟩

end ChargeLimit.ThermalJet
