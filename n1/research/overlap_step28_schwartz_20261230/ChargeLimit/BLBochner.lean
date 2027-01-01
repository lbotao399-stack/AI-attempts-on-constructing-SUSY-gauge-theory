import ChargeLimit.BLEdge
import ChargeLimit.BLRange

/-! The differentiated Dirichlet form dominates the actual discrete curvature term. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Brascamp.Grid

variable {I Ω : Type} {G : Grid I Ω} {i j : I} {x y : Ω} {f g u : Ω → ℝ}
variable {a : I → Ω → ℝ} {w : Ω → ℝ}
variable [Fintype I] [Fintype Ω]

lemma Rates.edge_positive (h : G.Rates w a) (i : I) (u : Ω → ℝ) :
    0 ≤ pairing (w ∘ G.step i) (G.D i u) (G.generator (G.shifted a i) (G.D i u)) := by
  change 0 ≤ ∑ x, w (G.step i x) * G.D i u x * ∑ j, G.part (G.shifted a i) j (G.D i u) x
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_nonneg fun j _ => h.edge_part i j u

lemma Rates.direction (h : G.Rates w a) (i : I) (u : Ω → ℝ) :
    (∑ x, w (G.step i x) * G.D i u x * ∑ j, G.curvature a x i j * G.D j u x) ≤
      pairing (w ∘ G.step i) (G.D i u) (G.D i (G.generator a u)) := by
  refine (le_add_of_nonneg_left (h.edge_positive i u)).trans ?_
  rw [pairing,pairing,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  simp only [Function.comp_apply]
  by_cases hx : G.live i x
  · rw [commute_D hx]
    linarith only [mul_nonneg (mul_nonneg (h.weight (G.step i x)).le
      (G.boundary_nonneg i x)) (sq_nonneg (G.D i u x))]
  rw [show G.D i u x = 0 from if_neg hx]
  simp

def Lower (G : Grid I Ω) (w : Ω → ℝ) (a : I → Ω → ℝ) (m : I → ℝ) (κ : ℝ) :=
  ∀ x : Ω, ∀ v : I → ℝ, (∀ i, ¬G.live i x → v i = 0) →
    κ * ∑ i, m i * (w (G.step i x) * (v i)^2) ≤
      ∑ i, m i * (w (G.step i x) * v i * ∑ j, G.curvature a x i j * v j)

def energy (G : Grid I Ω) (w : Ω → ℝ) (m : I → ℝ) (u : Ω → ℝ) :=
  ∑ i, m i * ∑ x, w (G.step i x) * (G.D i u x)^2

theorem Rates.bochner (h : G.Rates w a) {m : I → ℝ} {κ : ℝ} (hm : ∀ i, 0 ≤ m i)
    (hl : G.Lower w a m κ) (u : Ω → ℝ) :
    κ * G.energy w m u ≤
      ∑ i, m i * pairing (w ∘ G.step i) (G.D i u) (G.D i (G.generator a u)) := by
  refine le_trans ?_ (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (h.direction i u) (hm i))
  rw [energy]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm,Finset.sum_comm (s:=Finset.univ (α:=I))]
  apply Finset.sum_le_sum
  intro x _
  have he := hl x (fun i => G.D i u x) (fun _ e => if_neg e)
  simpa only [Finset.mul_sum] using he

end ChargeLimit.Brascamp.Grid
