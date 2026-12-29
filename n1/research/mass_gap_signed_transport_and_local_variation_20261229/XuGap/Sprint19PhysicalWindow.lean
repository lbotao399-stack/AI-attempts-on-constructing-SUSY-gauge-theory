import XuGap.Sprint19AffineRows
import XuGap.Sprint19HeldRead
import XuGap.Sprint19QuadraticWeight
import XuGap.Sprint19ScaleWitness
import XuGap.Sprint19JointWitness

/-!
# U16 finite physical-window comparison

This root assembles a version with affine row bounds, a common physical
held point, actual signed restoration and an exponential envelope. For
native second moments directly, use `Windows.Control.held_read`.
-/

noncomputable section
namespace XuGap.Sprint19
open MeasureTheory Real Matrix
open scoped Matrix

variable {I T G R J Q Ω E : Type*} [Fintype I] [DecidableEq I] [Fintype T] [DecidableEq T]
  [Fintype G] [DecidableEq G] [Fintype R] [Fintype J] [MeasurableSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem History.massOn_nonneg (H : History I Ω) (X : Chart I) {a : ℝ}
    (ha : 0 < a) (D : Set Ω) : 0 ≤ H.massOn X a D :=
  integral_nonneg fun z => Set.indicator_nonneg (fun x _ => (H.positive X ha x).le) z

/-- The same list, history, and numerical A extraction enter both readings.
The two answer maps can disagree. Arguments are pulled back to one physical
record as in `History.physical`. The last integral is the remaining signed
map change away from disagreements. -/
theorem physical_window
    {w : Windows I G} {A P : Rows G R} {a b k u K L MA MP : ℝ} {d f t : I → ℝ}
    (rows : w.RowControl A P L d f t)
    (hk : 0 ≤ K) (ia : ∀ i, IsUnit (w.gram A i).det) (ip : ∀ i, IsUnit (w.gram P i).det)
    (ca : ∀ i, ∑ x : w.patch i, |w.col A i x| ≤ K)
    (cp : ∀ i (y : w.patch i), ∑ x, |(w.gram P i)⁻¹ x y| ≤ K)
    (hA : Band (w.cov A) k u) (hP : Band (w.cov P) k u)
    (ha : 0 < a) (hb : 0 < b) (e : T ↪ I) (s : I → ℝ) (H : History T Ω)
    (list : Roster J Q) (ansA ansP : Ω → Q → Bool)
    (ba : ∀ q, Measurable fun z => ansA z q) (bp : ∀ q, Measurable fun z => ansP z q)
    (rawA rawP : J → Ω → E) (owner : J → E) :
    let X := Slice.fiber e (A := hA.chart (w.mean A)) hA s
    let Y := Slice.fiber e (A := hP.chart (w.mean P)) hP s
    let r := Slice.residual e (A := hA.chart (w.mean A)) hA s
    let ε := fun i => 2 * L * d i
    let δ := fun i => L * f i + d i * t i
    let S := fun i => L * t i
    let Γ := Slice.price a k u (columnSq K ε) (meanSq K ε δ S) (r ⬝ᵥ r)
    let F := list.total ansA rawA owner
    let B := list.total ansP rawP owner
    let D := list.disagreement ansA ansP
    AEStronglyMeasurable F H.base → AEStronglyMeasurable B H.base →
    (∀ᵐ z ∂H.base, ‖F z‖ ≤ MA * exp ((a - b) / 4 * X.energy (H.coord z))) →
    (∀ᵐ z ∂H.base, ‖B z‖ ≤ MP * exp ((a - b) / 4 * Y.energy (H.coord z))) →
    ‖H.read X a F - H.read Y a B‖ ≤
      √((Γ / 2 + (H.massOn X a D + H.massOn Y a D)) *
        ((MA ^ 2 + MP ^ 2) * (√(a / b)) ^ Fintype.card T)) + H.retained X Y a D F B := by
  intro X Y r ε δ S Γ F B D mf mg gf gg
  obtain ⟨hf, ef⟩ := History.finite_of_growth (H := H) (A := X) ha hb mf gf
  obtain ⟨hg, eg⟩ := History.finite_of_growth (H := H) (A := Y) ha hb mg gg
  have hd : MeasurableSet D := list.measurable_disagreement ansA ansP ba bp
  have h := (rows.control hk ia ip ca cp).held_read e s hA hP ha hd hf hg
  have hΓ : 0 ≤ Γ := by
    have hp := hA.kpos
    have hr := dot_nonneg r
    unfold Γ Slice.price columnSq meanSq
    positivity
  refine h.trans (add_le_add_right (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left ?_ (add_nonneg (div_nonneg hΓ (by norm_num))
      (add_nonneg (H.massOn_nonneg X ha D) (H.massOn_nonneg Y ha D))))) _)
  rw [add_mul]
  exact add_le_add ef eg

end XuGap.Sprint19

#print axioms XuGap.Sprint19.History.massOn_nonneg
#print axioms XuGap.Sprint19.physical_window

-- Also check the definitions and data types used throughout this packet.
#print axioms XuGap.Sprint19.Band
#print axioms XuGap.Sprint19.Chart
#print axioms XuGap.Sprint19.Chart.divergence
#print axioms XuGap.Sprint19.Chart.energy
#print axioms XuGap.Sprint19.Chart.law
#print axioms XuGap.Sprint19.Chart.mass
#print axioms XuGap.Sprint19.Chart.pdf
#print axioms XuGap.Sprint19.Chart.weight
#print axioms XuGap.Sprint19.Correlation.V
#print axioms XuGap.Sprint19.Correlation.decision
#print axioms XuGap.Sprint19.Correlation.flip
#print axioms XuGap.Sprint19.Correlation.matrix
#print axioms XuGap.Sprint19.Correlation.minus
#print axioms XuGap.Sprint19.Correlation.plus
#print axioms XuGap.Sprint19.History
#print axioms XuGap.Sprint19.History.FiniteRead
#print axioms XuGap.Sprint19.History.change
#print axioms XuGap.Sprint19.History.density
#print axioms XuGap.Sprint19.History.physical
#print axioms XuGap.Sprint19.History.read
#print axioms XuGap.Sprint19.History.second
#print axioms XuGap.Sprint19.Roster
#print axioms XuGap.Sprint19.Roster.accepts
#print axioms XuGap.Sprint19.Roster.disagreement
#print axioms XuGap.Sprint19.Roster.restored
#print axioms XuGap.Sprint19.Roster.total
#print axioms XuGap.Sprint19.Rows
#print axioms XuGap.Sprint19.Scale.normal
#print axioms XuGap.Sprint19.Scale.rows
#print axioms XuGap.Sprint19.Scale.window
#print axioms XuGap.Sprint19.Slice.price
#print axioms XuGap.Sprint19.Slice.push
#print axioms XuGap.Sprint19.Windows
#print axioms XuGap.Sprint19.Windows.Agree
#print axioms XuGap.Sprint19.Windows.Control
#print axioms XuGap.Sprint19.Windows.RowControl
#print axioms XuGap.Sprint19.Windows.coeff
#print axioms XuGap.Sprint19.Windows.col
#print axioms XuGap.Sprint19.Windows.cov
#print axioms XuGap.Sprint19.Windows.entry
#print axioms XuGap.Sprint19.Windows.gram
#print axioms XuGap.Sprint19.Windows.mean
#print axioms XuGap.Sprint19.Windows.origin
#print axioms XuGap.Sprint19.Windows.source
#print axioms XuGap.Sprint19.budget
#print axioms XuGap.Sprint19.columnSq
#print axioms XuGap.Sprint19.frobSq
#print axioms XuGap.Sprint19.jeff
#print axioms XuGap.Sprint19.meanSq
#print axioms XuGap.Sprint19.overlap
#print axioms XuGap.Sprint19.pairing
