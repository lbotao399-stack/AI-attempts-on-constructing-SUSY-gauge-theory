import ChargeLimit.MixingPairs

/-! On the ordered slots the equation contacts vanish exactly. This is the step allowing use of a projective normalization. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology
namespace ChargeLimit.Mixing
open Ordered Physical LatticeWard Intrinsic
variable {L : Regulators} {B : TestFamily} {D : Data}
variable {z y : ℂ} {p : Slot B} {r : ℕ → ℂ}
variable {G : ℕ → Cube.Normalizer} {N : ℕ+} {Z : Cube.Normalizer}
variable {β : ℝ} {c : SU2 → ℝ} {k : ℕ}
open Finite Contact

lemma collapse (hl : L.Scaling) {M : Auxiliary L} (hj : ∀ n, LatticeWard.Admissible (M n))
    (p : Slot B) {n : ℕ} (hn : L.β n ≠ 0) :
    probe B L hl.cutoff M p n =
      ∑ μ, stepped (L.a n) (insertWeights L M μ p.1.val (Fin.last 1)
        (LatticeWard.first p.label) n) (Fin.last 1) μ p.pair :=
  measured_eq _ hn hl.cutoff (hl.parity n) (hj n) _ _ _ p.ordered

theorem linear (h : Cube.Calibration L G) (hl : L.Scaling)
    (u v : Factors) (p : Slot B) {n : ℕ} (hn : L.β n ≠ 0) :
    probe B L hl.cutoff (family L G u v) p n =
      u p.1.val n * column B L hl.cutoff G 1 0 p n +
      v p.1.val n * column B L hl.cutoff G 0 1 p n := by
  rw [column,column,collapse hl (admissible h _ _) _ hn,
    collapse hl (M:=Cube.family L G 1 0) (fun j => (h.equivariant j).admissible _ _ _) _ hn,
    collapse hl (M:=Cube.family L G 0 1) (fun j => (h.equivariant j).admissible _ _ _) _ hn]
  simp only [stepped,insert_split h hl.cutoff,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

lemma linear_eventually (h : Cube.Calibration L G) (hl : L.Scaling)
    (u v : Factors) (p : Slot B) :
    probe B L hl.cutoff (family L G u v) p =ᶠ[atTop]
      fun n => u p.1.val n * column B L hl.cutoff G 1 0 p n +
        v p.1.val n * column B L hl.cutoff G 0 1 p n := by
  filter_upwards [hl.coupling.eventually (eventually_gt_atTop 0)] with n hn
  exact linear h hl _ _ _ hn.ne'

end ChargeLimit.Mixing
