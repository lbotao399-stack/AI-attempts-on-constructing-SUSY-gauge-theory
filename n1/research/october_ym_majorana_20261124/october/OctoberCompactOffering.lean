-- SPDX-License-Identifier: Apache-2.0
import YM.PhysicalNext.RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP.Rain.Glazing

/-! The October one-step gauge supplier on a nonempty compact subset of the real parameter line. -/
set_option autoImplicit false
noncomputable section
namespace YM.PhysicalNext.Repeat.Rain.OctoberRecovery
open Function Filter Set Lattice RG Pressure Pressure.Testing Tree Wilson Finset
open Push Push.AbsoluteSums Precision Exterior Next.Fluctuations SectorMeasure Work.E03 Work.F03
open ConnectedActivityE6 Channel Oriented SliceRows Control Window Coat DataKernel Pulse Animals
open Further.PhysicalPeriodLimitF933 Macrame Bloch Laurent Shell Census Raw Footprint Matter Deck Mint Greenbelt
open Poll Pond MeasureTheory ProbabilityTheory Stellar Gas Ursell Trees Blaze March
open AnalyticBridge VerifiedReset Collection Quotes Next.Scheduling Extra.Iteration Song Geo RG.Shoot
open Push.Uniform Brush Blaze.Frond Sienna Fare Lapis Metric Further.LogJets Height Input Org Supply Pane Slide
open Push.PriceCompiler ThroughLaunch Height Opera Boulevard Marlin Lantern Trio Roof
open Progress.DirectedRecipe Time
open scoped Topology BigOperators Classical Matrix.Norms.Frobenius ContDiff Interval InnerProductSpace
open JointLoad JointLoad.Heir JointLoad.Heir.Suite JointLoad.Psalm Clockwork

variable {G : Gauge} {X : Metals G} {D : Rolls X.p} {A : Alloy X D}
    {C : Targets X.p X.K} {Z : Expenses C} {F : ℕ → ℕ → Postage} {S : Time.Scouts (F:=F)}
    {p : Return.Wages} {v : ℕ → ℝ} {R : Register D Z p v} {E : ℕ → ℕ → Exchange}
    {bt : Baton G} {u t : Return.Wages} {Bn : ℕ → ℕ → Booth} {J : ℕ → ℕ → JointLoad.Clockwork.Menu}
    {P : ℕ → ℕ → JointLoad.Heir.Record} {L : ℕ → ℕ → JointLoad.Folio.Aux}
    {q : UVNext.CouplingReset.ResetPrices} {η : ℕ → ℝ} {r : ℕ → ℕ → ℕ} {T : Programs X.p}
    {Y : ℕ → ℕ → Cafe}
    (h : Roof.Sheltered (C:=T) (B:=Y) A bt u t r Bn J P L R S (1/16) (1/16) (1/8) E q η)
    (hh : WorksIn R A.post A.delay S) (ht : AsDivisors A.B.a.S)
    (hm' : ∀ j i, StepStages j i → (C j i).table = X.O)

include h hh ht hm'

theorem compact_offering {N m n : ℕ} (hm : m < N) {s : Set ℝ}
    (hs : s.Nonempty) (hK : IsCompact s) {Q : UVNext.CouplingReset.In A.B.a m n}
    (H : Curve (A.B.a.budget (m+1)) Q s)
    (hL : ∀ x ∈ s, Lives A.B.bake N (m+1) n (Q x) ∧ (Q x).beta ∈ band A.B.a (m+1)) :
    ∃ X' v', ∃ (τ : ℝ → ℝ) (M : Return.Wood A.B m n) (d : Return.Bookings A.B m n p)
      (χ : Push.SectorMeasure.Chi),
      (∀ x ∈ s, Return.atlas A.B N M d χ (radiusW Y) (Q x) X' (v' x) (τ x)) ∧
      (∀ x ∈ s, Collection.Local X' (A.B.a.budget m) (v' x) (forecastE A.B.a m)
        (forecastK A.B.a m S (Q x).beta)) ∧ Collection.Compared X' (A.B.a.budget m) v' s := by
  obtain ⟨a, ha⟩ := hs
  obtain ⟨Z'⟩ := Roof.arches h.conducts hm hL H (θ:=s) (y:=a) ha
  have hc := hm' _ _ (step_paid A.B.a m)
  let W := Classical.choice (Rain.learns (R:=R) (A:=A) hm h.conducts.income.grow.1 h.conducts.full)
  obtain ⟨d, hD, hE⟩ := (Rain.topped h hm Z' H hL hh hc ht W hK).exists
  let M := Classical.choice (Tree.select (A.B.a.clock.op m n).ratio (A.B.a.clock.op m n).patch.odd_side)
  let b := Opera.forum (m:=m) (n:=n) A.B R
  exact ⟨opening Z', paint Z' hL W d, stanzaFee Z' d M, M, b, Chi.canonical,
    fun x hx => sprint h hm Z' H hL hh hc W d x hx M b (hE x hx),
    fun x hx => varnish h hm Z' H hL hh hc W d x hx (hE x hx) (hD x hx),
    Rain.blinking h hm Z' H hL hh hc W d hE hD⟩

/-- Recover the published interval interface by using the compact producer. -/
theorem interval_offering : Use.Offering A.B S p (radiusW Y) := by
  constructor
  intro N m n hm a b hab s Q H hL
  exact compact_offering h hh ht hm' hm ⟨a, Set.left_mem_Icc.mpr hab⟩ isCompact_Icc H hL

-- Check the entire original declaration type, including all implicit parameters.
example : @interval_offering = @Rain.glazing := rfl

end YM.PhysicalNext.Repeat.Rain.OctoberRecovery
#print axioms YM.PhysicalNext.Repeat.Rain.OctoberRecovery.compact_offering
#print axioms YM.PhysicalNext.Repeat.Rain.OctoberRecovery.interval_offering
