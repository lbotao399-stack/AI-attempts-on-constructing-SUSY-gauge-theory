import ChargeLimit.Plaquettes.Jensen

/-! Recover a bound on an arbitrary marked loop from the logarithmic cost on at least half the coarse lattice. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Plaquettes

open Step17Prep.Finite
open Force (action energy chord faces loop)
open Bulk (count mean scale Estimates)
open Minor (fermionic)
variable {N : ℕ+} {i j k : Fin 4} {β r s t u d A B C : ℝ} {c : SU2 → ℝ}
  {U : GaugeField (N*2)} {x : Paper.Lattice N} {y : Paper.Lattice (N*2)} {L : Ordered.Regulators}
open Haar (Edge)
open Bulk (dir rank vertices pivots square changeAt hit miss pivot)
variable {e f : Edge (N*2)}
open Gibbs (kernel gaussian)
variable {w : SU2 → ℝ} {b : Bool}
variable {σ : Equiv.Perm (Fin 4)} {a : Paper.Lattice (N*2)}

lemma divide (hn : 2 ≤ N.val) (ha : 0 ≤ A) (hb : 1 ≤ β)
    (h : (rows N).card * t ≤ A * count N + 6 * Real.log β) :
    t ≤ 2*A + 12 * Real.log β / count N := by
  have hp : 0 < (count N:ℝ) := Bulk.Vpos N
  rcases lt_or_ge 0 t with ht|ht
  · have hh : (count N : ℝ) ≤ 2 * (rows N).card := by exact_mod_cast rows_card hn
    have he := mul_le_mul_of_nonneg_right hh ht.le
    rw [← sub_le_iff_le_add',le_div_iff₀ hp]
    linarith only [h,he]
  have hu := Real.log_nonneg hb
  exact ht.trans (by positivity)

lemma local_bound (K : Force.Collar c) (hn : 2 ≤ N.val) (hb : 1 ≤ β) (ha : 0 ≤ A)
    (hw : Continuous w) (hw' : ∀ g, 0 ≤ w g) (b : Bool)
    (a : Paper.Lattice (N*2)) (hij : i ≠ j)
    (hg : numerator K N β w / fermionic N β c ≤
      Real.exp (A*count N+6*Real.log β)) :
    mean β c (probe w b a i j) ≤ 2*A + 12 * Real.log β / count N := by
  let σ := Equiv.swap (0:Fin 4) j
  have hj : σ 0 = j := Equiv.swap_apply_left _ _
  have hi : σ.symm i ≠ 0 := by
    intro he
    exact hij ((σ.symm_apply_eq.mp he).trans hj)
  have h := (mean_exp K (zero_lt_one.trans_le hb) hw hw' b σ a hi).trans hg
  have hh := jensen β K.valid (aggregate_cont hw hw' b σ a _) h
  rw [aggregate_mean β K.valid hw hw',σ.apply_symm_apply,hj] at hh
  exact divide hn ha hb hh

end ChargeLimit.Plaquettes
