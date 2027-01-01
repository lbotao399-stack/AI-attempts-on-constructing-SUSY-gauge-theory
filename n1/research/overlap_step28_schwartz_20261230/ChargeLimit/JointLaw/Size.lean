import ChargeLimit.JointLaw.Coercive

/-! A matching upper estimate for arbitrary real combinations follows by Cauchy–Schwarz and the local second moment. -/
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
variable {w : Face → ℝ}

def total (X : Fan) := ∑ p, chord (X p) ^ 2

lemma total_cont : Continuous total := by
  unfold total
  refine continuous_finsetSum _ fun p _ => ?_
  have he : Continuous (fun X : Fan => chord (X p)) := Gibbs.continuous_chord.comp (continuous_apply p)
  exact he.pow 2

lemma pointwise (w : Face → ℝ) (X : Fan) :
    residual w 0 X ≤ (∑ p, w p ^ 2) * total X := by
  simp only [residual,Pi.zero_apply,sub_zero,combination]
  refine (Finset.sum_le_sum (s:=Finset.univ)
    (fun b _ => Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w
      (fun p => component (X p) b))).trans ?_
  rw [← Finset.mul_sum,Finset.sum_comm (s:=Finset.univ (α:=Fin 3))]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => ?_)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [Plaquette.component_sq]
  exact Contact.energy_upper _

lemma total_bound (H : Plaquettes.Thermal c R) (hc : IsCutoff c)
    (hn : 2 ≤ N.val) (hb : H.threshold ≤ β) (hl : Real.log β ≤ R * count N)
    (y : Paper.Lattice (N*2)) : β * mean β c (observe total y) ≤ 6 * H.hi := by
  have he : observe total y =
      fun U => ∑ p : Face, Plaquettes.variance 1 false y p.val.1 p.val.2 U := rfl
  rw [he,Plaquettes.sum β hc Finset.univ
    (fun p : Face => Plaquettes.variance 1 false y p.val.1 p.val.2)
    (fun _ _ => Plaquettes.variance_cont _ _ _ _ _),Finset.mul_sum]
  refine (Finset.sum_le_sum (fun p _ => (H.pointwise hn hb hl 1 false y p.property.ne).2)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Haar.six,nsmul_eq_mul]
  norm_num

lemma upper (H : Plaquettes.Thermal c R) (hc : IsCutoff c)
    (hn : 2 ≤ N.val) (hb : H.threshold ≤ β) (hl : Real.log β ≤ R * count N)
    (w : Face → ℝ) (y : Paper.Lattice (N*2)) :
    β * mean β c (observe (residual w 0) y) ≤ 6 * H.hi * ∑ p, w p ^ 2 := by
  have he : Continuous (fun U => (∑ p, w p ^ 2) * observe total y U) :=
    continuous_const.mul (observe_cont total_cont _)
  have ht := Plaquettes.mono β hc (observe_cont (residual_cont w 0) y)
    he (fun U => pointwise w _)
  rw [Plaquettes.const_mul] at ht
  refine (mul_le_mul_of_nonneg_left ht (zero_le_one.trans (H.large.trans hb))).trans ?_
  rw [mul_left_comm,mul_comm _ (∑ p, w p ^ 2)]
  exact mul_le_mul_of_nonneg_left (total_bound H hc hn hb hl y)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

end ChargeLimit.JointLaw
