import XuGap.Sprint19HeldPrice
import XuGap.Sprint19SignedRoster

/-!
# End-to-end signed finite-column bound with a held base point

`s` is a single physical array, not the same standardized innovation in
two different charts. Unheld variables are increments in the directions
listed by `e`. Both charts use this same parametrization.
-/

noncomputable section
namespace XuGap.Sprint19
open MeasureTheory Real Matrix
open scoped Matrix

variable {I G R T Ω E : Type*} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  [Fintype R] [Fintype T] [DecidableEq T] [MeasurableSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace History

/-- Coordinates supplied to all hard tests and all signed coefficient maps. -/
def physical (H : History T Ω) (e : T ↪ I) (s : I → ℝ) (z : Ω) : I → ℝ :=
  s + Slice.push e (H.coord z)

omit [Fintype I] [DecidableEq T] in
theorem physical_held (H : History T Ω) (e : T ↪ I) (s : I → ℝ) (z : Ω)
    {i : I} (hi : i ∉ Set.range e) : H.physical e s z i = s i := by
  rw [physical, Pi.add_apply, Slice.push_off e _ hi, add_zero]

omit [Fintype I] [DecidableEq T] in
theorem physical_free (H : History T Ω) (e : T ↪ I) (s : I → ℝ) (z : Ω)
    (j : T) : H.physical e s z (e j) = s (e j) + H.coord z j := by
  rw [physical, Pi.add_apply, Slice.push_at]

theorem conditional_read (H : History T Ω) (e : T ↪ I) (s : I → ℝ)
    {a k u : ℝ} (ha : 0 < a) (A : Chart I) (hA : Band A.C k u) (F : Ω → E) :
    H.read (Slice.fiber e (A := A) hA s) a F =
      ∫ z, (A.pdf a (H.physical e s z) / ∫ t, A.pdf a (s + Slice.push e t)) • F z ∂H.base := by
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z =>
    congrArg (fun p : ℝ => p • F z) (Slice.normalized_slice e hA ha s (H.coord z)).2.symm

end History

def columnSq (K : ℝ) (ε : I → ℝ) : ℝ := ∑ i, (K ^ 2 * ε i) ^ 2

def meanSq (K : ℝ) (ε δ S : I → ℝ) : ℝ := ∑ i, (S i * (K ^ 2 * ε i) + δ i * K) ^ 2

namespace Windows.Control

variable {w : Windows I G} {A P : Rows G R} {a K k u : ℝ} {ε δ S : I → ℝ}
  (h : w.Control A P K ε δ S) (e : T ↪ I) (s : I → ℝ)
  (hA : Band (w.cov A) k u) (hP : Band (w.cov P) k u)
include h

theorem held_entropy (ha : 0 < a) :
    let X := hA.chart (w.mean A)
    let Y := hP.chart (w.mean P)
    let d := Slice.residual e (A := X) hA s
    (Slice.fiber e (A := X) hA s).divergence (Slice.fiber e (A := Y) hP s) a ≤
      Slice.price a k u (columnSq K ε) (meanSq K ε δ S) (d ⬝ᵥ d) := by
  intro X Y d
  refine Slice.entropy e (A := X) (P := Y) hA hP s ha _ _ h.covariance_price ?_
  unfold meanSq dotProduct
  refine Finset.sum_le_sum fun i _ => ?_
  have hi := pow_le_pow_left₀ (abs_nonneg _) (h.mean_price i) 2
  rw [sq_abs, sq (w.mean A i - w.mean P i)] at hi
  exact hi

/-- At arbitrary common held data, price the full signed reading, using
a measurable joint disagreement event. For a roster, D can be exactly
`Roster.disagreement`, with both sides querying `H.physical e s z`. -/
theorem held_read (ha : 0 < a) {H : History T Ω} {F B : Ω → E} {D : Set Ω}
    (hd : MeasurableSet D)
    (hf : H.FiniteRead (Slice.fiber e (A := hA.chart (w.mean A)) hA s) a F)
    (hb : H.FiniteRead (Slice.fiber e (A := hP.chart (w.mean P)) hP s) a B) :
    let X := Slice.fiber e (A := hA.chart (w.mean A)) hA s
    let Y := Slice.fiber e (A := hP.chart (w.mean P)) hP s
    let d := Slice.residual e (A := hA.chart (w.mean A)) hA s
    let J := Slice.price a k u (columnSq K ε) (meanSq K ε δ S) (d ⬝ᵥ d)
    ‖H.read X a F - H.read Y a B‖ ≤
      √((J / 2 + (H.massOn X a D + H.massOn Y a D)) * (H.second X a F + H.second Y a B)) +
        H.retained X Y a D F B :=
  History.compare_hard ha hf hb hd (h.held_entropy e s hA hP ha)

end Windows.Control
end XuGap.Sprint19

#print axioms XuGap.Sprint19.History.physical_held
#print axioms XuGap.Sprint19.History.physical_free
#print axioms XuGap.Sprint19.History.conditional_read
#print axioms XuGap.Sprint19.Windows.Control.held_entropy
#print axioms XuGap.Sprint19.Windows.Control.held_read
