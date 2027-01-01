import ChargeLimit.JointLaw.Moment

/-! A quadratic form identity for six directions, at any fine offset and without using an index theorem. -/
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

open Matrix

lemma constant (β : ℝ) (hc : IsCutoff c) (x : Paper.Lattice N) (p q : Face) :
    Plaquette.gram N β c (x,p) (x,q) = Plaquette.block N β c p q := by
  rw [gram β hc,block β hc,moment_apply,moment_apply]
  have he : fineSite x = fineSite 0 + fineDisplacement x := by
    rw [← fineSite_translate,zero_add]
  have hh := Plaquettes.translate_mean β hc x
    (observe_cont (cross_cont p q) (fineSite (0:Paper.Lattice N)))
  rw [← hh,he]
  have hm (U : GaugeField (N*2)) :
      starAt (fineSite 0 + fineDisplacement x) U =
        starAt (fineSite 0) (translateGauge (fineDisplacement x) U) := by
    funext a
    rw [starAt,starAt,plaquette_translate]
  exact congrArg (mean (N:=N) β c) (funext fun U => congrArg (cross p q) (hm U))

lemma expand (w : Face → ℝ) (X : Fan) :
    residual w 0 X = ∑ p, w p * ∑ q, w q * cross p q X := by
  simp only [residual,Pi.zero_apply,sub_zero,combination,sq,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [cross,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

def row (w : Face → ℝ) (p : Face) (X : Fan) :=
  ∑ q, w q * cross p q X

lemma row_cont (w : Face → ℝ) (p : Face) : Continuous (row w p) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (cross_cont _ _)

lemma row_mean (β : ℝ) (hc : IsCutoff c) (y : Paper.Lattice (N*2)) (w : Face → ℝ) (p : Face) :
    mean β c (observe (row w p) y) = (moment β c y *ᵥ w) p := by
  have he (q : Face) : Continuous (fun U => w q * observe (cross p q) y U) :=
    continuous_const.mul (observe_cont (cross_cont _ _) _)
  have ht := Plaquettes.sum β hc Finset.univ _ (fun q _ => he q)
  simp only [Plaquettes.const_mul] at ht
  exact ht.trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

end ChargeLimit.JointLaw
