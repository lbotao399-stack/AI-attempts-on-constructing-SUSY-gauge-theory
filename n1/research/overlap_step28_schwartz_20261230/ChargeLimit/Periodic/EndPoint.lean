import ChargeLimit.Periodic.Limit

/-! Different nonzero schedules at the two volumes are allowed. In particular N⁻⁴ works without any fitted width. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.WindowBound

open Matrix
open Screening (mesh mesh_pos)
open RealWave (energy waves)
open Probe (faceCap)
variable {N : ℕ+} {h m n K r t : ℝ} {i j : Fin 4} {c : Root} {s : Bool}
variable {α : Type} {L : Filter α} {P S : α → ℕ+} {τ σ : α → ℝ} {a : ℝ}

theorem step (e : i ≠ j) (hm : 0 < m) (ha : 0 < a)
    (hn : Tendsto (fun x => (P x).val) L atTop) (hp : Tendsto (fun x => (S x).val) L atTop)
    (h : Tendsto (fun x => ((S x).val:ℝ) / (P x).val) L (𝓝 a))
    (hz : ∀ᶠ x in L, τ x ≠ 0) (hw : ∀ᶠ x in L, σ x ≠ 0)
    (ht : Tendsto (fun x => |τ x| * ((P x).val:ℝ)^3) L (𝓝 0))
    (hs : Tendsto (fun x => |σ x| * ((S x).val:ℝ)^3) L (𝓝 0)) :
    Tendsto (fun x => Secant.gauge (S x) i j m (σ x) - Secant.gauge (P x) i j m (τ x))
      L (𝓝 (beta * Real.log a)) ∧
    Tendsto (fun x => Secant.joint (S x) i j m (σ x) - Secant.joint (P x) i j m (τ x))
      L (𝓝 ((-3 / Real.pi^2) * Real.log a)) := by
  obtain ⟨_,hg,hj⟩ := simultaneous e hm hn hz ht
  obtain ⟨_,hg',hj'⟩ := simultaneous e hm hp hw hs
  exact ⟨FiniteScreen.compare ha h hg' hg,FiniteScreen.compare ha h hj' hj⟩

def pulse (N : ℕ+) := ((N.val:ℝ)^4)⁻¹

theorem explicit (e : i ≠ j) (hm : 0 < m) :
    (∀ᶠ N in atTop, Secant.Regular N i j m (pulse N)) ∧
    Tendsto (fun N => Secant.gauge N i j m (pulse N) - beta * Real.log N.val)
      atTop (𝓝 (Holonomy.constant i j m)) ∧
    Tendsto (fun N => Secant.joint N i j m (pulse N) - (-3 / Real.pi^2) * Real.log N.val)
      atTop (𝓝 (Holonomy.constant i j m + FiniteScreen.finitePart i j)) := by
  refine simultaneous (P:=id) (τ:=pulse) e hm FiniteScreen.nat_top
    (Eventually.of_forall fun N => by unfold pulse; positivity) ?_
  refine FiniteScreen.real_top.inv_tendsto_atTop.congr fun N => ?_
  simp only [pulse,id_eq,Pi.inv_apply]
  rw [abs_of_pos (by positivity : 0 < ((N.val:ℝ)^4)⁻¹)]
  field_simp

end ChargeLimit.VectorLoop.WindowBound
