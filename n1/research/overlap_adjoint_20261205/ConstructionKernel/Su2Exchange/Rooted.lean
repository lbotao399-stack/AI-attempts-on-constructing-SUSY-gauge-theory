import Su2Exchange.Changes

/-! Single-field hypotheses and the explicit cost of summing the two influence rows. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]


open XuGap.Su2Construction.Block XuGap.Su2Construction.Schur XuGap.Su2Construction.Quartic
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open SeaRoots OriginalMeasure OriginalMeasure.Occupied WardGram
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
open scoped Classical Matrix Matrix.L2OpNorm ComplexConjugate
attribute [local instance] slot_nonzero
variable {n : ℕ}
open Network
variable [NeZero n] {p : I → Site (n*3)} {s a g m K : ℝ} {D : Free n → I → ℝ}
variable {Y : Type} [MeasurableSpace Y] {P : (I → Y) → Remaining n → SU2} {u : Y → ℝ}
    {β M : ℝ} {V : Config n} {d : Window}
variable [Fintype E] [DecidableEq E] {γ : Measure Y} [SigmaFinite γ]
    {b : E → (I → Y) → ℝ} {t L R : ℝ}
    {X : E → Finset I} {B : I → Finset I} {H : Finset E} {v : E → ℝ} {c : ℝ}

/-- Data for the comparison. All analytic bounds refer to a single copy of
the field. In particular there is no assumption on the pair covariances. -/
structure Estimates (γ : Measure Y) (b : E → (I → Y) → ℝ) (u : Y → ℝ)
    (P : (I → Y) → Remaining n → SU2) (β m : ℝ) (V : Config n) (c : ℝ)
    (X : E → Finset I) (B : I → Finset I) (H : Finset E) (v : E → ℝ)
    (p : I → Site (n*3)) (D : Free n → I → ℝ) (s g K t L R : ℝ) : Prop where
  transport : Transfer γ b P β m V c
  localChange : Changes P u g D
  sum : Budget p s K D
  measurable : Measurable u
  weights : ∀ e, Measurable (b e)
  positive : ∀ e w, 0 ≤ b e w
  moment : ExponentialMoment γ b u t L
  time : 0 < t
  radius : 0 ≤ R
  coefficients : ∀ e, 0 ≤ v e
  support : Supported X b
  cover : BallCover X B H
  ratios : Controlled b u R X H v
  rows : ∀ i, Row (Sum.elim X B) (activity L t R v)
    (fun j l => separation (n:=n) (p j) (p l)) (2*s) i ≤ 1
  coupling : 0 ≤ g
  cost : 0 ≤ K

def pairCost (a s m K t L : ℝ) :=
  (2 * (16/t^2 * L^2) + 1) * (entryCost a s m K)^2 / 2

theorem pairCost_nonneg (a s m K t L : ℝ) : 0 ≤ pairCost a s m K t L := by
  unfold pairCost
  positivity

end XuGap.Su2Construction.Exchange
end

/-! Exponential decay of the actual normalized entry covariance from one-copy estimates on the full slice. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]


open XuGap.Su2Construction.Block XuGap.Su2Construction.Schur XuGap.Su2Construction.Quartic
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open SeaRoots OriginalMeasure OriginalMeasure.Occupied WardGram
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
open scoped Classical Matrix Matrix.L2OpNorm ComplexConjugate
attribute [local instance] slot_nonzero
variable {n : ℕ}
open Network
variable [NeZero n] {p : I → Site (n*3)} {s a g m K : ℝ} {D : Free n → I → ℝ}
variable {Y : Type} [MeasurableSpace Y] {P : (I → Y) → Remaining n → SU2} {u : Y → ℝ}
    {β M : ℝ} {V : Config n} {d : Window}
variable [Fintype E] [DecidableEq E] {γ : Measure Y} [SigmaFinite γ]
    {b : E → (I → Y) → ℝ} {t L R : ℝ}
    {X : E → Finset I} {B : I → Finset I} {H : Finset E} {v : E → ℝ} {c : ℝ}

omit [DecidableEq I] in
theorem sum_estimate (hD : Budget p s K D) (hg : 0 ≤ g) (hs : 0 ≤ s)
    (ha : s < a) (hk : 0 ≤ K) (i j k r : Slot n) (m : ℝ) :
    (∑ l, ∑ q, influence a m g D i j l * influence a m g D k r q *
      Real.exp (-s * separation (n:=n) (p l) (p q))) ≤
      (entryCost a s m K)^2 * g^2 *
      Real.exp (-s * distance i k - a * distance i j - a * distance k r) := by
  have hi := influence_pos hD hg a m i j
  have hj := influence_pos hD hg a m k r
  have hp (x : Slot n) (d : I → ℝ) (hd : ∀ l, 0 ≤ d l) : 0 ≤ chargeRow p s x d :=
    sum_nonneg fun l _ => mul_nonneg (hd l) (Real.exp_pos _).le
  have h₁ := influence_row (m:=m) hD hg hs ha hk i j
  have h₂ := influence_row (m:=m) hD hg hs ha hk k r
  apply (spatial_pair p hs i k hi hj).trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul h₁ h₂ (hp k _ hj)
    ((hp i _ hi).trans h₁)) (Real.exp_pos _).le).trans_eq
  rw [show -s * distance i k - a * distance i j - a * distance k r =
    -s * distance i k + -a * distance i j + -a * distance k r by ring,
    Real.exp_add,Real.exp_add]
  ring

theorem physical_pair (he : Even n) (hm : 0 ≤ m) (hM : m ≤ M) (hd : Room d M)
    (hp : 0 < partition β m V) (hs : 0 ≤ s) (ha : s < d.rate)
    (h : Estimates γ b u P β m V c X B H v p D s g K t L R) (i j k r : Slot n) :
    ‖pairCov β m V i j k r‖ ≤ pairCost d.rate s m K t L * g^2 *
      Real.exp (-s * distance i k - d.rate * distance i j - d.rate * distance k r) := by
  obtain ⟨f,hf,hf'⟩ := hybrid_reading he hm hM hd hp h.localChange i j
  obtain ⟨q,hq,hq'⟩ := hybrid_reading he hm hM hd hp h.localChange k r
  obtain ⟨hint,hread⟩ := transfer_pair he h.transport i j k r hf hq
  have hz := (transfer_partition he h.transport).symm ▸ mul_pos h.transport.scale hp
  have bound := criterion h.measurable h.weights h.positive h.moment h.time h.radius
    h.coefficients h.support h.cover h.ratios hz hint hs
    (fun l => separation_zero (n:=n) (p l)) (fun l y w => separation_triangle (n:=n) (p l) (p y) (p w))
    h.rows (influence_pos h.sum h.coupling d.rate m i j)
    (influence_pos h.sum h.coupling d.rate m k r) hf' hq'
  unfold normalizer at hread
  rw [hread,norm_mul,Complex.norm_ofNat] at bound
  have htotal := bound.trans (mul_le_mul_of_nonneg_left
    (sum_estimate h.sum h.coupling hs ha h.cost i j k r m) (by positivity))
  unfold pairCost
  linarith only [htotal]

end XuGap.Su2Construction.Exchange
end

/-! Rooted local norm for the complete connected spin, color and position kernel. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]


open XuGap.Su2Construction.Block XuGap.Su2Construction.Schur XuGap.Su2Construction.Quartic
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open SeaRoots OriginalMeasure OriginalMeasure.Occupied WardGram
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
open scoped Classical Matrix Matrix.L2OpNorm ComplexConjugate
attribute [local instance] slot_nonzero
variable {n : ℕ}
open Network
variable [NeZero n] {p : I → Site (n*3)} {s a g m K : ℝ} {D : Free n → I → ℝ}
variable {Y : Type} [MeasurableSpace Y] {P : (I → Y) → Remaining n → SU2} {u : Y → ℝ}
    {β M : ℝ} {V : Config n} {d : Window}
variable [Fintype E] [DecidableEq E] {γ : Measure Y} [SigmaFinite γ]
    {b : E → (I → Y) → ℝ} {t L R : ℝ}
    {X : E → Finset I} {B : I → Finset I} {H : Finset E} {v : E → ℝ} {c : ℝ}

def rootedCost (a s r m K t L : ℝ) :=
  3 * (pairCost a s m K t L * slotCost (a-r)^2) * slotCost (s-2*r)

/-- The connected quartic on the given fiber, including all three
pairings, without a residual term proportional to volume. -/
theorem physical_rooted {r : ℝ} (he : Even n) (hm : 0 ≤ m) (hM : m ≤ M)
    (hd : Room d M) (hp : 0 < partition β m V) (hr : 0 ≤ r) (hs : 2*r < s)
    (ha : s < d.rate) (h : Estimates γ b u P β m V c X B H v p D s g K t L R) (i : Slot n) :
    rootedNorm r (Quartic.vertex β m V) i ≤ rootedCost d.rate s r m K t L * g^2 := by
  have hc := pairCost_nonneg d.rate s m K t L
  apply (rooted_of_point hr (show r < d.rate by linarith) hs
    (mul_nonneg hc (sq_nonneg g)) i
    (fun j k l => physical_pair he hm hM hd hp (by linarith) ha h i j k l)).trans_eq
  unfold rootedCost
  ring

end XuGap.Su2Construction.Exchange
end
