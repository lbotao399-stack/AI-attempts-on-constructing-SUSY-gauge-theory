import ChargeLimit.SignedDetection
import ChargeLimit.SignedRows

/-! The sign disagreement persists with a single bare external generator and the true oriented vacuum denominator. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Thermal

open Laplace (action prefactor mean partition heat rate Vanishes)
open TreeHaar (Free fill)
open Haar (law)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β ε κ : ℝ}

namespace Signed
open Equation (Mark)
open Model (Smooth averageC)
open Tree (Tangent)
variable {P : ℝ → GaugeField N} {A : Tree.Links N} {V : GaugeField N}

variable (x : Lattice N) (α : Fin 4) (q : Component N)

lemma invariant (β : ℝ) (hc : IsCutoff c) :
    TreeHaar.Invariant (Adapter.schedule β hc x α) := by
  intro U
  have he : Forest.reduce U = gaugeTransform (Forest.lift U) U := rfl
  simp only [Adapter.match_row,he,Optimum.ward_anchored (Forest.anchor U)]

def old (hc : IsCutoff c) (P : ℝ → GaugeField N) (β t : ℝ) :=
  ratio β hc (Adapter.schedule β hc x α) (gluino q) (P t)

def literal (hc : IsCutoff c) (P : ℝ → GaugeField N) (β t : ℝ) :=
  ratio β hc (Tree.response β hc 1 0 x α) (gluino q) (P t)

theorem old_read (hc : IsCutoff c) (hP : Smooth P) (k : Tangent P A) :
    CResponds (old x α q hc P) (test 1 (gluino q) (Model.gauge A x α)) :=
  transfer (Y:=fun β => Adapter.schedule β hc x α) (B:=fun _ => gluino q)
    hc k (Weak.const _) (fun _ hp => schedule hc hp.ne' x α)
    (fun β _ => invariant x α β hc) (fun φ => Model.schedule x α φ hc hP k)

theorem literal_read (hc : IsCutoff c) (hP : Smooth P) (k : Tangent P A) :
    CResponds (literal x α q hc P) (2 * test 1 (gluino q) (Model.gauge A x α)) := by
  have h := equations (B:=fun _ => gluino q) hc hP k (Weak.const _) 1 0 x α
  simp only [Model.symbol,mul_one,neg_zero,zero_smul,add_zero,map_smul,smul_eq_mul] at h
  exact h

theorem sign_test (hc : IsCutoff c) (hn : 1 < N.val) :
    let P := Tree.lift (Tree.stripeField N)
    ∃ x, ∀ α, ∃ q, ∃ Y : ℂ, Y ≠ 0 ∧
      CResponds (old x α q hc P) Y ∧ CResponds (literal x α q hc P) (2*Y) ∧
      ¬ CResponds (literal x α q hc P) (-2*Y) ∧
      (∀ᶠ β in atTop, _root_.deriv (literal x α q hc P β) 0 ≠
        -2 * _root_.deriv (old x α q hc P β) 0) ∧
      ∀ᶠ p in punctured, literal x α q hc P p.1 p.2 ≠ -2 * old x α q hc P p.1 p.2 := by
  obtain ⟨x,hx⟩ := stripe hn
  refine ⟨x,fun α => ?_⟩
  obtain ⟨q,hq⟩ := hx α
  let Y := test 1 (gluino q) (Model.gauge (Tree.stripeField N) x α)
  have h := old_read x α q hc (Model.lifted _) (Tree.lifted (Tree.stripeField N))
  have l := literal_read x α q hc (Model.lifted _) (Tree.lifted (Tree.stripeField N))
  have hz : 2*Y ≠ -2*Y := by
    intro e
    apply hq
    change Y = 0
    linear_combination e / 4
  refine ⟨q,Y,hq,h,l,fun h' => hz (tendsto_nhds_unique l.joint h'.joint),?_,?_⟩
  · have ht := l.reversed.sub (h.reversed.const_mul (-2))
    filter_upwards [ht.eventually_ne (sub_ne_zero.mpr hz)] with β hb
    exact sub_ne_zero.mp hb
  have ht := l.joint.sub (h.joint.const_mul (-2))
  filter_upwards [ht.eventually_ne (sub_ne_zero.mpr hz)] with p hp
  intro he
  apply hp
  rw [he,mul_div_assoc,sub_self]

end Signed

end ChargeLimit.Thermal
