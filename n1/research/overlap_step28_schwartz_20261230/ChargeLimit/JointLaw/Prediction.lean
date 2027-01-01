import ChargeLimit.JointLaw.Guard

/-! Every prediction from the five other planes leaves at least a positive multiple of inverse beta in mean squared color error. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.JointLaw

open Step17Prep.Finite
open Force (action energy chord faces loop)
open Bulk (count mean dir rank vertices pivots square changeAt hit miss pivot)
open Haar (Edge Face)
open Plaquettes (rows marked marks frame axes place turn_cont move)
variable {N : ℕ+} {i j k d : Fin 4} {β r s t u A B C R : ℝ} {c : SU2 → ℝ}
  {U : GaugeField (N*2)} {x : Paper.Lattice N} {y : Paper.Lattice (N*2)}
  {e f : Edge (N*2)} {σ : Equiv.Perm (Fin 4)} {p q : Face}
variable {W F G : Fan → ℝ} {X Y : Fan} {τ : ℝ}
open Plaquette (component)
open Plaquettes (deviation width spike)
variable {g h : SU2} {v : Fin 3 → ℝ}

theorem expense (hc : IsCutoff c) : Nonempty (Expense c) := by
  obtain ⟨d,C,hd,h₁,hg⟩ := Bulk.gaussian_bound
  obtain ⟨H⟩ := conditional hc (zero_le_one.trans h₁)
  refine ⟨⟨max H.threshold ((d⁻¹)^2),H.large.trans (le_max_left _ _),H.value,H.pos,?_⟩⟩
  intro N β t hn hb ht p P y
  obtain ⟨hβ,hβ'⟩ := max_le_iff.mp hb
  have hp := H.large.trans hβ
  obtain ⟨r,hr,hu,hs,_⟩ := Bulk.radius hd hp hβ'
  refine (P.compare β t hc y).trans (H.log_test hn hβ hr hu (P.continuous _ _)
    (P.nonnegative _ _) (p:=p) ?_ y)
  intro X
  have ht' := Real.one_le_exp_iff.mpr ht
  have hv : 0 < β := zero_lt_one.trans_le hp
  have hg' := hg (width β t) (r/Real.exp t) (by unfold width; positivity) (by positivity)
    (Plaquettes.width_scale hu t) ((div_le_self hr.le ht').trans hs)
  refine (P.mass hv t X).trans ((mul_le_mul_of_nonneg_left hg'
    (by positivity : 0 ≤ Real.exp t ^ 3)).trans_eq ?_)
  rw [div_pow]
  field_simp

def floor (H : Expense c) (R : ℝ) := (Real.exp (H.value + 12*R + 2) ^ 2)⁻¹

lemma floor_pos (H : Expense c) (R : ℝ) : 0 < floor H R := by unfold floor; positivity

theorem prediction (H : Expense c) (hn : 2 ≤ N.val) (hb : H.threshold ≤ β)
    (hR : 0 ≤ R) (hl : Real.log β ≤ R * count N)
    (P : Predictor p) (y : Paper.Lattice (N*2)) :
    floor H R ≤ β * mean β c (observe P.error y) := by
  have hp := H.pos
  have ht := H.bound hn hb (by positivity : 0 ≤ H.value + 12*R + 2) P y
  have hv : 12 * Real.log β / count N ≤ 12*R := by
    rw [div_le_iff₀ (Bulk.Vpos N)]
    linarith only [hl]
  rw [floor,inv_le_iff_one_le_mul₀ (by positivity)]
  rw [width] at ht
  linarith only [hp,hR,ht,hv]

end ChargeLimit.JointLaw
