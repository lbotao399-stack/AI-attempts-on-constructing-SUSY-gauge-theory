-- SPDX-License-Identifier: Apache-2.0
import OctoberCompactDescent

/-! Lift a compact metric parameter family to the Cantor set and descend the exact October move. -/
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

section Parameter
/-- The five original Curve fields, on a parameter space with its own topology. -/
structure Surface {G : Gauge} {n : Side} {ι : Type*} [TopologicalSpace ι]
    (P : BudgetPoint) (Q : ι → RG.Rep G n) : Prop where
  beta : Continuous fun i => (Q i).beta
  v : Continuous fun i => (Q i).v
  reg : ∀ i j, (Q i).activities.reg = (Q j).activities.reg
  forced : ∀ i j, (Q i).activities.forced = (Q j).activities.forced
  continuous : ∀ ε : ℝ, 0 < ε → ∀ i, ∀ᶠ j in 𝓝 i,
    deviation P (Q i).activities (Q j).activities ε

variable {ι : Type*} [TopologicalSpace ι] {G : Gauge} {n : Side} {P : BudgetPoint}
    {Q : ι → RG.Rep G n} {s : Set ℝ} {f : ℝ → ι}

theorem Surface.pullback (H : Surface P Q) (hc : ContinuousOn f s) : Curve P (Q ∘ f) s := by
  refine ⟨H.beta.comp_continuousOn hc, H.v.comp_continuousOn hc, fun x _ y _ => H.reg (f x) (f y),
    fun x _ y _ => H.forced (f x) (f y), ?_⟩
  intro ε he x hx
  exact (hc x hx).eventually (H.continuous ε he (f x))

theorem Surface.descend [T2Space ι] (hs : IsCompact s) (hc : ContinuousOn f s)
    (hf : Set.SurjOn f s Set.univ) {z : ℝ → RG.Rep G n}
    (heq : s.EqOn z (Q ∘ f)) (H : Curve P z s) : Surface P Q := by
  letI : CompactSpace s := isCompact_iff_compactSpace.mp hs
  let g : s → ι := fun x => f x
  have hg : Continuous g := continuousOn_iff_continuous_restrict.mp hc
  have sur : Function.Surjective g := by
    intro i
    obtain ⟨x, hx, h⟩ := hf (Set.mem_univ i)
    exact ⟨⟨x,hx⟩,h⟩
  have hz (x : s) : z x = Q (g x) := heq x.property
  have quot := hg.isClosedMap.isQuotientMap hg sur
  constructor
  · apply quot.continuous_iff.mpr
    exact (continuousOn_iff_continuous_restrict.mp H.beta).congr (fun x => congrArg RG.Rep.beta (hz x))
  · apply quot.continuous_iff.mpr
    exact (continuousOn_iff_continuous_restrict.mp H.v).congr (fun x => congrArg RG.Rep.v (hz x))
  · intro i j
    obtain ⟨x,rfl⟩ := sur i
    obtain ⟨y,rfl⟩ := sur j
    rw [← hz x, ← hz y]
    exact H.reg _ x.property _ y.property
  · intro i j
    obtain ⟨x,rfl⟩ := sur i
    obtain ⟨y,rfl⟩ := sur j
    rw [← hz x, ← hz y]
    exact H.forced _ x.property _ y.property
  · intro ε he i
    have around (x : s) (hxi : g x = i) :
        ∀ᶠ y in 𝓝 x, deviation P (Q i).activities (Q (g y)).activities ε := by
      have near := H.continuous ε he x x.property
      rw [← map_nhds_subtype_val x] at near
      change ∀ᶠ y : s in 𝓝 x, deviation P (z x).activities (z y).activities ε at near
      filter_upwards [near] with y hy
      rwa [hz x, hz y, hxi] at hy
    have near := hg.isClosedMap.eventually_nhds_fiber
      (p:=fun y => deviation P (Q i).activities (Q (g y)).activities ε) i around
    filter_upwards [near] with j hj
    obtain ⟨y,rfl⟩ := sur j
    exact hj y rfl

end Parameter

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

/-- One full October gauge move with its original prices on any nonempty compact metric family. -/
theorem compact_metric_step {ι : Type*} [MetricSpace ι] [CompactSpace ι] [Nonempty ι]
    {N m n : ℕ} (hm : m < N) (g : G.Simple) {Q : ι → RG.Rep G (A.B.a.S.side (m+1) n)}
    (H : Surface (A.B.a.budget (m+1)) Q)
    (hL : ∀ i, Lives A.B.bake N (m+1) n (Q i) ∧ (Q i).beta ∈ band A.B.a (m+1)) :
    ∃ z : ι → RG.Rep G (A.B.a.S.side m n), Surface (A.B.a.budget m) z ∧
      ∀ i, A.B.Move N m n (z i) (Q i) ∧
        |(z i).beta - ((Q i).beta + A.B.kin.alpha N m)| ≤ UVNext.CouplingReset.width A.B.a m q ∧
        (A.B.a.budget m).threshold^2 * |(z i).beta - ((Q i).beta + A.B.kin.alpha N m)| ≤
          forecastE A.B.a m := by
  classical
  obtain ⟨k, hk, hsur⟩ := exists_nat_bool_continuous_surjective_of_compact ι
  let π := k ∘ cantorSetHomeomorphNatToBool
  have hπ : Continuous π := hk.comp cantorSetHomeomorphNatToBool.continuous
  let f (x : ℝ) := if hx : x ∈ cantorSet then π ⟨x,hx⟩ else Classical.choice (inferInstance : Nonempty ι)
  have hfx (x : cantorSet) : f x = π x := dif_pos x.property
  have hc : ContinuousOn f cantorSet := continuousOn_iff_continuous_restrict.mpr
    (hπ.congr fun x => (hfx x).symm)
  have hf : Set.SurjOn f cantorSet Set.univ := by
    intro i _
    obtain ⟨x, hx⟩ := (hsur.comp cantorSetHomeomorphNatToBool.surjective) i
    exact ⟨x, x.property, (hfx x).trans hx⟩
  have curve := H.pullback hc
  let live := fun x (_ : x ∈ cantorSet) => hL (f x)
  obtain ⟨X', v', τ, M, d, χ, ha, hl, w, hw, hcomp⟩ :=
    compact_offering_factors h hh ht hm' hm hf ⟨0,zero_mem_cantorSet⟩ isCompact_cantorSet curve hL
  have hatlas (x : ℝ) (hx : x ∈ cantorSet) :
      Return.atlas A.B N M d χ (radiusW Y) ((Q ∘ f) x) X' (w x) ((τ ∘ f) x) := by
    rw [← hw hx]
    exact ha (f x)
  have hloc (x : ℝ) (hx : x ∈ cantorSet) :
      Collection.Local X' (A.B.a.budget m) (w x) (forecastE A.B.a m)
        (forecastK A.B.a m S ((Q ∘ f) x).beta) := by
    rw [← hw hx]
    exact hl (f x)
  obtain ⟨hcurve, hmove⟩ := h.conducts.machine.run hm (Q:=Q ∘ f) live g M d χ hatlas hloc hcomp curve
  let z (i : ι) := Return.result A.B N (fun _ => Q i) X' (fun _ => v' i) 0
  have hz : cantorSet.EqOn (Return.result A.B N (Q ∘ f) X' w) (z ∘ f) := by
    intro x hx
    have hv : w x = v' (f x) := (hw hx).symm
    simp only [z, Function.comp_apply, Return.result, UVNext.CouplingReset.Template.install,
      UVNext.CouplingReset.Template.trial, UVNext.CouplingReset.board, Return.ledger, terms,
      UVNext.CouplingReset.predictor, UVNext.CouplingReset.scalar, UVNext.CouplingReset.target, hv]
  refine ⟨z, Surface.descend isCompact_cantorSet hc hf hz hcurve, ?_⟩
  intro i
  obtain ⟨x,hx,rfl⟩ := hf (Set.mem_univ i)
  have eq := hz hx
  change _ = z (f x) at eq
  rw [← eq]
  have hm' := (hmove x hx).2
  exact ⟨hm'.1, hm'.2.1, hm'.2.2.1⟩

end YM.PhysicalNext.Repeat.Rain.OctoberRecovery
#print axioms YM.PhysicalNext.Repeat.Rain.OctoberRecovery.Surface.pullback
#print axioms YM.PhysicalNext.Repeat.Rain.OctoberRecovery.Surface.descend
#print axioms YM.PhysicalNext.Repeat.Rain.OctoberRecovery.compact_metric_step
