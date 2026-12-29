import XuGap.Sprint19TiltedHistory

/-!
# Joint finite-window price for signed readings at one physical field

The field, auxiliary history, roster and scalar extraction are shared.
A disagreement covers every listed query. On its complement the numerical
change is the signed sum of accepted differences before any norm is taken.
-/

noncomputable section
namespace XuGap.Sprint19
open Real MeasureTheory Matrix
open scoped Matrix

variable {I T G R J Q Ω Tag E : Type*} [Fintype I] [DecidableEq I]
  [Fintype T] [DecidableEq T] [Fintype G] [DecidableEq G] [Fintype R] [Fintype J]
  [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Evaluate on a physical field and one complete auxiliary record. -/
structure PhysicalMap (I Tag J Q E : Type*) where
  answer : ((I → ℝ) × Tag) → Q → Bool
  raw : J → ((I → ℝ) × Tag) → E

namespace Roster

open scoped Classical in
def acceptedChange (L : Roster J Q) (b : Ω → Q → Bool)
    (f g : J → Ω → E) (z : Ω) : E :=
  ∑ j, if L.accepts b j z then f j z - g j z else 0

omit [NormedSpace ℝ E] [MeasurableSpace Ω] in
theorem signed_difference (L : Roster J Q) (b c : Ω → Q → Bool)
    (f g : J → Ω → E) (owner : J → E) {z : Ω} (hz : z ∉ L.disagreement b c) :
    L.total b f owner z - L.total c g owner z = L.acceptedChange b f g z := by
  unfold total acceptedChange
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [restored_eq, restored_eq]
  by_cases h : L.accepts b j z
  · rw [if_pos h, if_pos ((L.accepts_iff b c hz j).mp h), if_pos h]
  · rw [if_neg h, if_neg (mt (L.accepts_iff b c hz j).mpr h), if_neg h, sub_zero]

end Roster

/-- The integrable native growth regime has b = (1 - 2α)a with 0 ≤ α < 1/2.
Here M controls the two whole restored sums and N controls their signed
accepted change. The two probabilities are taken at b. -/
theorem weighted_window {w : Windows I G} {A P : Rows G R} {a b k u K M N : ℝ}
    {ε δ S : I → ℝ} (hw : w.Control A P K ε δ S)
    (hA : Band (w.cov A) k u) (hP : Band (w.cov P) k u)
    (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (e : T ↪ I) (s : I → ℝ) (H : History T Ω) (tags : Ω → Tag)
    (L : Roster J Q) (F G' : PhysicalMap I Tag J Q E) (owner : J → E) :
    let X := Slice.fiber e (A := hA.chart (w.mean A)) hA s
    let Y := Slice.fiber e (A := hP.chart (w.mean P)) hP s
    let r := Slice.residual e (A := hA.chart (w.mean A)) hA s
    let Γ := Slice.price b k u (columnSq K ε) (meanSq K ε δ S) (r ⬝ᵥ r)
    let Λ := √((u ^ 2 * Fintype.card T) * (k ^ 4 * (u ^ 4 * (k ^ 4 * columnSq K ε)))) / 2
    let recd := fun z => (H.physical e s z, tags z)
    let ans := F.answer ∘ recd
    let other := G'.answer ∘ recd
    let f := fun j => F.raw j ∘ recd
    let g := fun j => G'.raw j ∘ recd
    let V := L.total ans f owner
    let W := L.total other g owner
    let D := L.disagreement ans other
    (∀ q, Measurable fun z => ans z q) → (∀ q, Measurable fun z => other z q) →
    AEStronglyMeasurable V H.base → AEStronglyMeasurable W H.base →
    (∀ᵐ z ∂H.base, X.weight (a - b) (H.coord z) * ‖V z‖ ≤ M) →
    (∀ᵐ z ∂H.base, Y.weight (a - b) (H.coord z) * ‖W z‖ ≤ M) →
    (∀ᵐ z ∂H.base, z ∉ D →
      min (X.weight (a - b) (H.coord z)) (Y.weight (a - b) (H.coord z)) *
        ‖L.acceptedChange ans f g z‖ ≤ N) →
    ‖H.read X a V - H.read Y a W‖ ≤ (√(a / b)) ^ Fintype.card T *
      (M * (a / b * √Γ) + (M * ((a - b) / b) * Λ + N) +
        M * (H.massOn X b D + H.massOn Y b D)) := by
  intro X Y r Γ Λ recd ans other f g V W D ma mp mv mw hv hw' diff
  have hΛ : |log (X.mass b) - log (Y.mass b)| ≤ Λ :=
    Chart.log_mass_bound (A := X) (P := Y)
      (Slice.fiber_band e hA s) (Slice.fiber_band e hP s) hb
      (Slice.covariance e hA hP s _ hw.covariance_price)
  refine History.weighted_read ha hb hba hM hN hΛ (hw.held_entropy e s hA hP hb)
    mv mw hv hw' (L.measurable_disagreement ans other ma mp) ?_
  filter_upwards [diff] with z hz
  intro hd
  rw [show V z - W z = L.acceptedChange ans f g z from
    L.signed_difference ans other f g owner hd]
  exact hz hd

end XuGap.Sprint19

#print axioms XuGap.Sprint19.PhysicalMap
#print axioms XuGap.Sprint19.Roster.acceptedChange
#print axioms XuGap.Sprint19.Roster.signed_difference
#print axioms XuGap.Sprint19.weighted_window
