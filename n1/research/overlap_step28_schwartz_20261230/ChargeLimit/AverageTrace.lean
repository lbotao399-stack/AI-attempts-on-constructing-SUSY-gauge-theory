import ChargeLimit.PositiveAverage
import ChargeLimit.AtInfinity

/-! The averaged vacuum trace uses a fixed two-point functional.
It is still a continuous homogeneous quadratic cost, with zeros
detected sector by sector. -/
noncomputable section
open MeasureTheory Filter Paper
open scoped Topology
namespace ChargeLimit.Physical.Moment
open Cells

def tileAdj (z y : ℂ) (α : Fin 2) : Family :=
  fun R => currentStar R z y 3 (Fin.castAdd 2 α) (tile standard)

def clockCut (z y : ℂ) (α : Fin 2) : Family := fun R => leftTest R z y α 11

def cell (z y : ℂ) (α : Fin 2) :=
  tileAdj z y α * clockCut z y α + clockCut z y α * tileAdj z y α

def total (x : Fit) : Family := ∑ α : Fin 2, cell (x 0) (x 1) α

def cost (M : Functional) (x : Fit) : ℝ := (M (total x)).re

lemma tile_mem (z y : ℂ) (α : Fin 2) : tileAdj z y α ∈ words 1 :=
  (current_star (f:=tile standard) z y 3 (Fin.castAdd 2 α) (supported.compact supported_tile)).degree

lemma clock_mem (z y : ℂ) (α : Fin 2) : clockCut z y α ∈ words 1 := (left z y α 11).degree

lemma pair_mem {A B : Family} (ha : A ∈ words 1) (hb : B ∈ words 1) :
    A * B + B * A ∈ words 2 := by
  have he := (words (1+1)).add_mem (Moment.mul ha hb) (Moment.mul hb ha)
  rw [show (1:ℕ)+1=2 by decide] at he
  exact he

lemma cell_mem (z y : ℂ) (α : Fin 2) : cell z y α ∈ words 2 :=
  pair_mem (tile_mem z y α) (clock_mem z y α)

lemma total_mem (x : Fit) : total x ∈ words 2 :=
  (words 2).sum_mem (fun α _ => cell_mem _ _ α)

lemma cost_eq {T : QuantumTheory} (V : Kinematics T) (x : Fit) :
    cost (value T) x = costTrace V x := by
  rw [cost,total,map_sum,Complex.re_sum,costTrace,trace]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [value_eq V]
  simp only [cell,Pi.add_apply,Pi.mul_apply,tileAdj,clockCut,leftTest,reading,currents]

lemma cell_quad (M : Functional) (α : Fin 2) :
    ∃ a b c d, ∀ x : Fit, M (cell (x 0) (x 1) α) = quad a b c d x := by
  let J := clockCut 1 0 α
  let L := clockCut 0 1 α
  let K := tileAdj 1 0 α
  let N := tileAdj 0 1 α
  refine ⟨M (K*J + J*K),M (N*J + J*N),M (K*L + L*K),M (N*L + L*N),fun x => ?_⟩
  have he : clockCut (x 0) (x 1) α = x 0 • J + x 1 • L :=
    funext fun T => split_current T (x 0) (x 1) 3 (Fin.castAdd 2 α) _
  have hf : tileAdj (x 0) (x 1) α = star (x 0) • K + star (x 1) • N :=
    funext fun T => split_star T (x 0) (x 1) 3 (Fin.castAdd 2 α) _
  rw [cell,he,hf]
  simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,map_add,map_smul,smul_eq_mul,quad]
  ring

lemma cost_quad (M : Functional) : ∃ a b c d, ∀ x, cost M x = (quad a b c d x).re := by
  obtain ⟨a,b,c,d,h⟩ := cell_quad M 0
  obtain ⟨e,f,g,i,k⟩ := cell_quad M 1
  refine ⟨a+e,b+f,c+g,d+i,fun x => ?_⟩
  rw [cost,total,Fin.sum_univ_two,map_add,h,k]
  congr 1
  unfold quad
  ring

lemma cost_continuous (M : Functional) : Continuous (cost M) := by
  obtain ⟨a,b,c,d,h⟩ := cost_quad M
  simp_rw [funext h]
  unfold quad
  fun_prop

lemma cost_smul (M : Functional) (x : Fit) (r : ℂ) :
    cost M (r • x) = ‖r‖ ^ 2 * cost M x := by
  obtain ⟨a,b,c,d,h⟩ := cost_quad M
  have he : quad a b c d (r • x) = (↑(‖r‖ ^ 2 : ℝ) : ℂ) * quad a b c d x := by
    rw [Complex.ofReal_pow,← Complex.mul_conj']
    simp only [quad,Pi.smul_apply,smul_eq_mul,star_mul',Complex.star_def]
    ring
  rw [h,h,he,Complex.re_ofReal_mul]

lemma cost_at_zero {M : Functional} {x : ℕ → Fit} {u : Fit}
    (he : Tendsto (cost M ∘ x) atTop (𝓝 0)) (hx : Tendsto (fun n => ‖x n‖) atTop atTop)
    (hu : Tendsto (Escape.unit ∘ x) atTop (𝓝 u)) : cost M u = 0 := by
  have hs : Tendsto (Escape.scale ∘ x) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hx
  apply tendsto_nhds_unique ((cost_continuous M).continuousAt.tendsto.comp hu)
  have hz (y : Fit) : Escape.unit y = (Escape.scale y : ℂ) • y := by
    ext i
    simp [Escape.unit,Complex.real_smul]
  simp only [Function.comp_def,hz,cost_smul,Complex.norm_real]
  simpa only [Function.comp_def,mul_zero] using (hs.norm.pow 2).mul he

end ChargeLimit.Physical.Moment
