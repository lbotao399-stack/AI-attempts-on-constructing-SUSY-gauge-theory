-- SPDX-License-Identifier: Apache-2.0
import YM.PhysicalNext.RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP.Rain.Glazing

/-! Factor the compact October supplier through equal parameter values. -/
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
open Match JointLoad JointLoad.Heir JointLoad.Heir.Suite JointLoad.Psalm Clockwork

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

/-- Choose the guides on parameter values, so equal readings under the cover give
identical output sources. Select a single vacuum fee for each target value. -/
theorem compact_offering_factors {ι : Type*} {N m n : ℕ} (hm : m < N) {s : Set ℝ}
    {f : ℝ → ι} (hf : Set.SurjOn f s Set.univ) (hs : s.Nonempty) (hK : IsCompact s)
    {Q : ι → RG.Rep G (A.B.a.S.side (m+1) n)}
    (H : Curve (A.B.a.budget (m+1)) (Q ∘ f) s)
    (hL : ∀ i, Lives A.B.bake N (m+1) n (Q i) ∧ (Q i).beta ∈ band A.B.a (m+1)) :
    ∃ X' v', ∃ (τ : ι → ℝ) (M : Return.Wood A.B m n) (d : Return.Bookings A.B m n p)
      (χ : Push.SectorMeasure.Chi),
      (∀ i, Return.atlas A.B N M d χ (radiusW Y) (Q i) X' (v' i) (τ i)) ∧
      (∀ i, Collection.Local X' (A.B.a.budget m) (v' i) (forecastE A.B.a m)
        (forecastK A.B.a m S (Q i).beta)) ∧
      ∃ w, s.EqOn (v' ∘ f) w ∧ Collection.Compared X' (A.B.a.budget m) w s := by
  classical
  obtain ⟨a, ha⟩ := hs
  choose pre hpre hval using fun i : ι => hf (Set.mem_univ i)
  choose guides prices using fun i : ι =>
    Opera.feature A.B R hm h.conducts.full h.conducts.income (hL i).1 (hL i).2
  have hreg (i : ι) : (Q (f a)).activities.reg = (Q i).activities.reg := by
    simpa only [Function.comp_apply, hval] using H.reg _ ha _ (hpre i)
  have hforced (i : ι) : (Q (f a)).activities.forced = (Q i).activities.forced := by
    simpa only [Function.comp_apply, hval] using H.forced _ ha _ (hpre i)
  let allies (i : ι) : Alliance (guides (f a)) (guides i) 1 0 :=
    staple ((hL (f a)).1.path.trans (hL i).1.path.symm) (hreg i) (hforced i)
  let Z' : Roof.Embrasure (N:=N) (Y:=R) (Q ∘ f) s a :=
    ⟨fun x => guides (f x), fun x => prices (f x), ha, fun x => allies (f x), fun _ => rfl⟩
  let live := fun x (_ : x ∈ s) => hL (f x)
  have hc := hm' _ _ (step_paid A.B.a m)
  let W := Classical.choice (Rain.learns (R:=R) (A:=A) hm h.conducts.income.grow.1 h.conducts.full)
  obtain ⟨d, hD, hE⟩ := (Rain.topped h hm Z' H live hh hc ht W hK).exists
  let M := Classical.choice (Tree.select (A.B.a.clock.op m n).ratio (A.B.a.clock.op m n).patch.odd_side)
  let b := Opera.forum (m:=m) (n:=n) A.B R
  let v' (i : ι) :=
    let offer := W.offers d ⟨(Q i).beta, (hL i).2⟩
    let γ := A.B.kin.alpha N m
    let e := Trio.base (Rain.lint C A m) (radiusB (A.B.a.clock.hatBeta m))
    poursP (A.B.a.budget m) (lens Z') (Marlin.bison
      (Meadow.timbres (allies i) (χ:=Chi.canonical) γ d)
      (Trio.ornament (screens C A m) offer)
      (Trio.insight (A.B.a.budget m) (allies i) γ d (screens C A m) e offer))
  let τ := fun i => stanzaFee Z' d M (pre i)
  have eqv (x : ℝ) (hx : x ∈ s) : v' (f x) = paint Z' live W d x := by
    change v' (f x) = v' (f (Z'.latch x))
    rw [Z'.click x hx]
  have chosen (i : ι) : paint Z' live W d (pre i) = v' i := by
    simpa only [hval] using (eqv (pre i) (hpre i)).symm
  refine ⟨opening Z', v', τ, M, b, Chi.canonical, ?_, ?_, paint Z' live W d,
    fun x hx => eqv x hx, Rain.blinking h hm Z' H live hh hc W d hE hD⟩
  · intro i
    simpa only [chosen, τ, Function.comp_apply, hval] using
      sprint h hm Z' H live hh hc W d (pre i) (hpre i) M b (hE _ (hpre i))
  · intro i
    simpa only [chosen, Function.comp_apply, hval] using
      varnish h hm Z' H live hh hc W d (pre i) (hpre i) (hE _ (hpre i)) (hD _ (hpre i))

end YM.PhysicalNext.Repeat.Rain.OctoberRecovery
#print axioms YM.PhysicalNext.Repeat.Rain.OctoberRecovery.compact_offering_factors
