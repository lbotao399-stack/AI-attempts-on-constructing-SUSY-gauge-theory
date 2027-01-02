import Su2Exchange.ThreeRows

/-! A gauge estimate and a one-copy energy estimate imply the full connected quartic bound. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]

open XuGap.Su2Construction.Block XuGap.Su2Construction.Quartic
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open SeaRoots OriginalMeasure OriginalMeasure.Occupied WardGram
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
open scoped Classical Matrix Matrix.L2OpNorm ComplexConjugate
attribute [local instance] slot_nonzero
variable {n : ℕ}
open Network Fine Weighted
variable [NeZero n] {β m : ℝ} {d : Window} {V : Config n} {z : Remaining n → SU2}
variable {s : ℝ} {f : Slot (n*3) → (Remaining n → SU2) → ℝ}
variable {p : I → Site (n*3)} {J N : ℕ} {D : ℝ}
variable {Y : Type} {P : (I → Y) → Remaining n → SU2} {u : Y → ℝ} {R δ : ℝ}

variable [Fintype E] [MeasurableSpace Y] {γ : Measure Y} {b : E → (I → Y) → ℝ} {c : ℝ}
variable {t L g K : ℝ} {X : E → Finset I} {v : E → ℝ}
variable {D' : Free n → I → ℝ}

/-- The hypotheses left on gauge coordinates. The only fermionic quantity
in a probability bound is the actual lifted weight in the one-copy moment. -/
structure GaugeChart (γ : Measure Y) (b : E → (I → Y) → ℝ) (P : (I → Y) → Remaining n → SU2)
    (β m : ℝ) (V : Config n) (c : ℝ) (p : I → Site (n*3)) (u : Y → ℝ)
    (X : E → Finset I) (v : E → ℝ) (z : Remaining n → SU2)
    (D' : Free n → I → ℝ) (D s g K t L R δ : ℝ) (J B : ℕ) : Prop where
  law : GaugeChange γ b P β V c
  killed : ∀ w, gaugeDensity β (slice V (P w)) = 0 → full b w = 0
  site : Measurable u
  weights : ∀ e, Measurable (b e)
  positive : ∀ e w, 0 ≤ b e w
  tail : Moment (reference I γ) (liftedLaw b P m V) (fun w j => t * (u (w j))^2) L
  location : multiplicity (n:=n) p s D
  finiteRange : LocalMap p J P
  diameter : BallCover X (nearby p B) ∅
  weightsLocal : Supported X b
  image : SmallImage p J P u R δ z
  short : Controlled b u R X ∅ v
  nonnegative : ∀ e, 0 ≤ v e
  cost : ∀ i, Row X (fun e => 4*v e) (rho (n:=n) p) (2*(s/8)) i ≤ 1/2
  change : Changes P u g D'
  budget : Budget p (s/8) K D'

theorem fiber_mono (s : ℝ) (hm : 0 ≤ m) (hm' : m ≤ 1) : fiberCost s m ≤ fiberCost s 0 := by
  unfold fiberCost schurCost liftDifference massCost
  rw [abs_of_nonneg (sub_nonneg.mpr hm'),sub_zero,abs_one]
  gcongr
  linarith

theorem root_mono (hs : 0 < s) (hm : 0 ≤ m) (hm' : m ≤ 1) (hK : 0 ≤ K) (t L : ℝ) :
    rootedCost s (s/8) (s/32) m K t L ≤ rootedCost s (s/8) (s/32) 0 K t L := by
  have hf := fiberCost_nonneg s m
  have hcost := cost_pos (show 0 < s/8-2*(s/32) by linarith)
  have hsite : 0 ≤ siteCost (s-s/8) := by unfold siteCost; positivity
  unfold rootedCost pairCost entryCost
  gcongr
  exact fiber_mono s hm hm'

variable [DecidableEq E] [SigmaFinite γ] {B : ℕ}

/-- After the gauge-coordinate estimates, the norm bound holds for
every retained slot and every mass between zero and one with one constant. -/
theorem gauge_criterion (he : Even n) (hm : 0 ≤ m) (hm' : m ≤ 1) (hd : Room d 1)
    (hp : 0 < partition β m V) (hD : 0 ≤ D) (ht : 0 < t) (hg : 0 ≤ g) (hK : 0 ≤ K)
    (hr : 0 ≤ R) (hδ : 0 ≤ δ) (hl : 2*(N+J) ≤ B)
    (hpf : 4 * smallCoeff d.rate δ N * rowCost d.rate D J ≤ 1/4)
    (htail : badCost d.rate D B * (L^2 * Real.exp (-t*R^2)) ≤ 1/4)
    (H : GaugeChart γ b P β m V c p u X v z D' D d.rate g K t L R δ J B) (i : Slot n) :
    rootedNorm (d.rate/32) (vertex β m V) i ≤
      rootedCost d.rate (d.rate/8) (d.rate/32) 0 K t L * g^2 := by
  obtain ⟨a,ha⟩ := extend_log hm hm' hd V β
  have hs := d.rate_pos
  obtain ⟨hw,hw'⟩ := field_weights ha z H.law.measurable H.weights H.positive
  obtain ⟨hx,hc,hb,hv⟩ := combined_controls hs hm hm' hδ ha H.image hl H.short H.diameter
    H.nonnegative H.weightsLocal H.finiteRange
  have h : Estimates γ (withPfaffian b a z P) u P β m V (c / pfChange a z)
      (Sum.elim X (expandedShell p J)) (nearby p B)
      ((∅ : Finset E).disjSum (longShells n N))
      (Sum.elim v (uniformFactors n d.rate (smallCoeff d.rate δ N)))
      p D' (d.rate/8) g K t L R :=
    ⟨field_transfer he hm hm' ha z H.law, H.change, H.budget, H.site, hw, hw',
      lifted_moment he hm hm' ha z H.killed H.tail,ht,hr,hv,hx,hc,hb,
      fun j => combined_row hs H.location hD hδ hpf htail j (H.cost j),hg,hK⟩
  exact (physical_rooted (r:=d.rate/32) he hm hm' hd hp (by positivity)
    (by linarith) (by linarith) h i).trans
      (mul_le_mul_of_nonneg_right (root_mono hs hm hm' hK t L) (sq_nonneg _))

end XuGap.Su2Construction.Exchange
end
