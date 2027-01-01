import ChargeLimit.JointLaw.Telescope

/-! Telescope the six logarithmic increments. No disintegration of the physical measure is required. -/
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

def price (H : Budget c A) (N : ℕ+) (β τ : ℝ) :=
  H.value + 12 * Real.log β / count N - Real.log τ

lemma Budget.step (H : Budget c A) (hc : IsCutoff c)
    (hn : 2 ≤ N.val) (hb : H.threshold ≤ β) (hr : 0 < r) (hu : β*r^2 = 1)
    (ht : 0 < τ) (he : τ ≤ A*r^3) (p : Face) (hw : Continuous W) (hp : ∀ X, 0 < W X)
    (y : Paper.Lattice (N*2)) :
    mean β c (logRead W y) ≤ mean β c (logRead (average p W) y) + price H N β τ := by
  have hd := ratio_cont τ p hw hp
  have hv := fun X => (ratio_pos ht p hw hp X).le
  have hz := H.log_test hn hb hr hu hd hv (p:=p)
    (fun X => (ratio_mass τ p hw hp X).le.trans he) y
  have h₁ := log_cont hw hp y
  have h₂ := log_cont (average_cont p hw) (average_pos p hw hp) y
  have hd' : Continuous (fun U => logRead W y U - logRead (average p W) y U) := h₁.sub h₂
  have hx : mean β c (logRead W y) - mean β c (logRead (average p W) y) -
      (-Real.log τ) ≤ mean β c (probe (ratio τ p W) y) := by
    rw [← Plaquettes.mean_sub β hc h₁ h₂,← Plaquettes.constant N β hc (-Real.log τ),
      ← Plaquettes.mean_sub β hc hd' (continuous_const (y:=-Real.log τ))]
    exact Plaquettes.mono _ hc (hd'.sub continuous_const) (probe_cont hd hv _)
      (fun U => log_ratio_le ht p hw hp _)
  unfold price
  linarith only [hz,hx]

theorem Budget.chain (H : Budget c A) (hc : IsCutoff c)
    (hn : 2 ≤ N.val) (hb : H.threshold ≤ β) (hr : 0 < r) (hu : β*r^2 = 1)
    (ht : 0 < τ) (he : τ ≤ A*r^3) (S : Finset Face) (hw : Continuous W)
    (hp : ∀ X, 0 < W X) (hs : Uses S W) (y : Paper.Lattice (N*2)) :
    mean β c (logRead W y) ≤ Real.log (mass W) + S.card * price H N β τ := by
  induction S using Finset.induction_on generalizing W with
  | empty =>
    rw [show logRead W y = fun _ => Real.log (mass W) by
      exact funext fun U => congrArg Real.log (congrFun hs.empty (starAt y U)),Plaquettes.constant _ β hc]
    simp
  | @insert p S h ih =>
    have hi := ih (average_cont p hw) (average_pos p hw hp) hs.remove
    rw [mass_average p hw] at hi
    rw [Finset.card_insert_of_notMem h,Nat.cast_add,Nat.cast_one]
    linarith only [hi,H.step hc hn hb hr hu ht he p hw hp y]

end ChargeLimit.JointLaw
