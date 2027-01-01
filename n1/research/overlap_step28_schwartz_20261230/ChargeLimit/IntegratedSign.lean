import ChargeLimit.IntegratedRows
import ChargeLimit.ScoreStripe

/-! A nonzero signed test on the genuine conditional integral for every period larger than one. -/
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

open Tree (symmetricForce stripe stripeField)

def original (hc : IsCutoff c) (P : ℝ → GaugeField N) (x : Lattice N) (i : Fin 4) (a : Fin 3)
    (β t : ℝ) := average β c (Adapter.ward β (wilsonFamily N β hc) x i a) (P t)

def source (hc : IsCutoff c) (P : ℝ → GaugeField N) (x : Lattice N) (i : Fin 4) (a : Fin 3)
    (β t : ℝ) := average β c (Adapter.literal β (wilsonFamily N β hc) x i a) (P t)

theorem sign_exact (hc : IsCutoff c) (P : ℝ → GaugeField N) (x : Lattice N) (i : Fin 4) (a : Fin 3)
    (β t : ℝ) :
    source hc P x i a β t = 2 * original hc P x i a β t := by
  have he : Adapter.literal β (wilsonFamily N β hc) x i a =
      fun U => 2 * Adapter.ward β (wilsonFamily N β hc) x i a U :=
    funext fun U => Adapter.coefficient _ _ _ _ _ U
  rw [source,he,scale_average,original]

theorem sign_test (hc : IsCutoff c) (hn : 1 < N.val) :
    let P := Tree.lift (stripeField N)
    ∃ i x, ∃ Y : ℝ, Y ≠ 0 ∧ Responds (original hc P x i 0) Y ∧
      Responds (source hc P x i 0) (2*Y) ∧ ¬ Responds (source hc P x i 0) (-2*Y) ∧
      (∀ᶠ β in atTop, _root_.deriv (source hc P x i 0 β) 0 ≠
        -2*_root_.deriv (original hc P x i 0 β) 0) ∧
      ∀ᶠ p in punctured, source hc P x i 0 p.1 p.2 ≠ -2 * original hc P x i 0 p.1 p.2 := by
  let P := Tree.lift (stripeField N)
  obtain ⟨i,x,hi⟩ := Tree.work_ne (Tree.stripe_transverse N) (Tree.stripe_active hn)
  let Y := symmetricForce (stripeField N 0) i x
  have hy : Y ≠ 0 := by simpa [Y,stripeField] using hi
  have h : Responds (original hc P x i 0) Y := ward x i 0 hc (lifted _) (Tree.lifted _)
  have l : Responds (source hc P x i 0) (2*Y) := literal x i 0 hc (lifted _) (Tree.lifted _)
  have hz : 2*Y ≠ -2*Y := by intro he; apply hy; linarith
  refine ⟨i,x,Y,hy,h,l,fun hh => hz (tendsto_nhds_unique l.joint hh.joint),?_,?_⟩
  · have ht := l.reversed.sub (h.reversed.const_mul (-2))
    filter_upwards [ht.eventually_ne (sub_ne_zero.mpr hz)] with β hb
    exact sub_ne_zero.mp hb
  filter_upwards [h.joint.eventually_ne hy] with p he
  intro heq
  have h0 := sign_exact hc P x i 0 p.1 p.2
  have q : original hc P x i 0 p.1 p.2 = 0 := by linarith
  apply he
  rw [q,zero_div]

end Model

end ChargeLimit.Thermal
