import ChargeLimit.SlideTranslate
import ChargeLimit.ScoreTrace

/-! Two ambient smooth functions restricting exactly to the physical Wilson energy and the complete cutoff product. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Thermal

open Laplace (action prefactor mean partition heat rate Vanishes)
open TreeHaar (Free fill)
open Haar (law)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β ε κ : ℝ}

namespace Model
open Tree (Tangent)
open Forest (optimum)
open Laplace (point Ambient)
open Haar (Edge)
variable {P : ℝ → GaugeField N} {A : Tree.Links N} {D : Tree.Links (N*2)}

def traceFace (p : Force.Face N) (X : Fields N) : ℝ :=
  Tree.realTrace (X (p.1,p.2.1) * X (p.1 + unitStep p.2.1,p.2.2) *
    star (X (p.1,p.2.2) * X (p.1 + unitStep p.2.2,p.2.1)))

def energy (X : Fields N) := ∑ p ∈ Force.faces N, (1 - traceFace p X / 2)

def cutoff (K : Force.Collar c) (X : Fields N) :=
  ∏ p ∈ Force.faces N, K.k (traceFace p X)

lemma traceFace_value (p : Force.Face N) (U : GaugeField (N*2)) :
    traceFace p (point U) = Force.tr (Force.loop p U) := rfl

lemma energy_value (U : GaugeField (N*2)) : energy (point U) = Force.action U := rfl

lemma cutoff_value (K : Force.Collar c) (U : GaugeField (N*2)) :
    cutoff K (point U) = wilsonWeight 0 c U := by
  rw [Laplace.weight_eq _ K.valid,zero_mul,Real.exp_zero,one_mul,cutoff]
  simp only [traceFace_value,K.eq]

variable (n : ℕ)

lemma traceFace_regular (p : Force.Face N) : ContDiff ℝ n (traceFace p) := by
  have e (i : Edge (N*2)) : ContDiff ℝ n (fun X : Fields N => X i) :=
    contDiff_apply ℝ _ i
  exact Tree.realTrace.contDiff.comp (((e (p.1,p.2.1)).mul
    (e (p.1 + unitStep p.2.1,p.2.2))).mul ((starL' ℝ).contDiff.comp
      ((e (p.1,p.2.2)).mul (e (p.1 + unitStep p.2.2,p.2.1)))))

lemma energy_regular (N : ℕ+) : ContDiff ℝ n (energy (N:=N)) :=
  ContDiff.sum fun p _ => contDiff_const.sub ((traceFace_regular n p).div_const 2)

lemma product_regular (K : Force.Collar c) (s : Finset (Force.Face N)) :
    ContDiff ℝ n (fun X => ∏ p ∈ s, K.k (traceFace p X)) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact contDiff_const
  | @insert p s hp ih =>
    simp only [Finset.prod_insert hp]
    have hk : ContDiff ℝ n K.k := by simpa using contDiff_infty.mp K.smooth n
    exact (hk.comp (traceFace_regular n p)).mul ih

lemma cutoff_regular (K : Force.Collar c) (N : ℕ+) :
    ContDiff ℝ n (cutoff (N:=N) K) := product_regular n K _

lemma traceFace_smooth (p : Force.Face N) : ContDiff ℝ 2 (traceFace p) :=
  traceFace_regular 2 p

lemma energy_smooth (N : ℕ+) : ContDiff ℝ 2 (energy (N:=N)) :=
  energy_regular 2 N

lemma product_smooth (K : Force.Collar c) (s : Finset (Force.Face N)) :
    ContDiff ℝ 2 (fun X => ∏ p ∈ s, K.k (traceFace p X)) :=
  product_regular 2 K s

lemma cutoff_smooth (K : Force.Collar c) (N : ℕ+) :
    ContDiff ℝ 2 (cutoff (N:=N) K) := cutoff_regular 2 K N

end Model

end ChargeLimit.Thermal
