import ChargeLimit.JetQuadratic

/-! Comparison of the transverse Taylor estimate with the full SU(2) chord sum. -/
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

lemma norm_size (u : LocalHaar.Space E) : ‖u‖^2 ≤ size u := by
  apply (Real.le_sqrt (norm_nonneg _) (Asymptotic.size_nonneg u)).mp
  have h := Real.sqrt_nonneg (size u)
  refine (pi_norm_le_iff_of_nonneg h).mpr fun e =>
    (pi_norm_le_iff_of_nonneg h).mpr fun i => ?_
  rw [Real.norm_eq_abs,← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  exact (Finset.single_le_sum (f:=fun j => (u e j)^2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)).trans (Finset.single_le_sum (f:=fun a => ∑ j, (u a j)^2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ e))

def chart (F : ℝ × Links E → ℝ) (p : ℝ × LocalHaar.Space E) := F (p.1,put p.2)

lemma near (h : ContDiffAt ℝ ∞ (chart F) 0) (hf : Flat (chart F)) (n : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ p : ℝ × Links E in 𝓝 (0,1),
      |jet F n p| ≤ M * Gibbs.distSq p.2 1 := by
  have h2 : ContDiffAt ℝ 2 (jet (chart F) n) 0 :=
    (jet_smooth h n).of_le (WithTop.coe_le_coe.mpr (le_top (a:=(2:ENat))))
  obtain ⟨C,hc,he⟩ := (hf.iterate h n).envelope h2
  obtain ⟨b,J,hb,hj,hd⟩ := Asymptotic.read_bound
  have ht := continuous_snd.tendsto ((0:ℝ),(1:Links E))
  have hg : Tendsto (fun p : ℝ × Links E => (p.1,get p.2)) (𝓝 (0,1)) (𝓝 0) := by
    have hl := ((LocalHaar.get_cont E).tendsto.comp ht)
    rw [LocalHaar.get_one] at hl
    exact (continuous_fst.tendsto _).prodMk_nhds hl
  refine ⟨C*J,mul_pos hc hj,?_⟩
  filter_upwards [hg.eventually he,ht.eventually (LocalHaar.right E),
    ht.eventually (closedBall_mem_nhds _ hb)] with p hp hu hv
  change |jet F n (p.1,put (get p.2))| ≤ C * ‖get p.2‖^2 at hp
  change put (get p.2) = p.2 at hu
  rw [hu] at hp
  rw [mul_assoc]
  exact hp.trans (mul_le_mul_of_nonneg_left ((norm_size _).trans (hd _ hv)) hc.le)

end ChargeLimit.ThermalJet
