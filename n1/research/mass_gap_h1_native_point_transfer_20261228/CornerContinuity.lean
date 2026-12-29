import D4Bridge.OrderedCorners

/-! Positive separation at each finite log time allows joint continuity without a uniform distance bound down to the collision. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι}
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointMultiplet Z.fields.susy V τ} {C : MultipletChart Z F} {s l : V}

variable {α : Type} {G : SphereFlows α} {ρ : SphereLaw}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {A : AngleModes ρ G E} {O : WilsonTable E V} {ω : UnitSphere₃}
variable {t₀ : ℝ}

abbrev EquatorTime (t₀ : ℝ) :=
  {ω : UnitSphere₃ // ω.val 0 = 0} × Set.Ici t₀

def movingSites (p : EquatorTime t₀) : Spatial × Spatial :=
  (Real.exp (-p.2.val) • halfSite p.1.val, Real.exp (-p.2.val) • (-halfSite p.1.val))

theorem continuous_sites (t₀ : ℝ) : Continuous (movingSites (t₀ := t₀)) := by
  have hw : Continuous (fun p : EquatorTime t₀ => halfSite p.1.val) :=
    continuous_const.smul (spatialPart.continuous.comp
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)))
  have hr : Continuous (fun p : EquatorTime t₀ => Real.exp (-p.2.val)) :=
    (continuous_subtype_val.comp continuous_snd).neg.rexp
  exact (hr.smul hw).prodMk (hr.smul hw.neg)

theorem pair_at_time (C : MultipletChart Z F) (t₀ : ℝ) (a w : V) (e : ℝ) :
    Continuous (fun p : EquatorTime t₀ => chartPair C (movingSites p).1 (movingSites p).2 a w e) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  exact (chart_pair_continuous C a w e (z := movingSites p)
    (split_sites p.1.property p.2.val)).comp (continuous_sites t₀).continuousAt

theorem forecast_at_time [FiniteDimensional ℂ E]
    (C : MultipletChart Z F) (A : AngleModes ρ G E)
    (hc : ∀ j, ContinuousOn (O.c j) (Set.Ici t₀)) (a w : V) (e : ℝ) :
    Continuous (fun p : EquatorTime t₀ => C.full (O.value a w (1,A.eval p.1.val) p.2.val) e) := by
  let f : V →ₗ[ℂ] H →L[ℂ] H := (LinearMap.proj e).comp C.full
  have hm : Continuous (fun p : EquatorTime t₀ => ((1:ℂ),A.eval p.1.val)) :=
    continuous_const.prodMk (A.cont.comp (continuous_subtype_val.comp continuous_fst))
  change Continuous (fun p : EquatorTime t₀ => f (O.value a w (1,A.eval p.1.val) p.2.val))
  simp only [WilsonTable.value,map_sum,map_smul]
  apply continuous_finset_sum
  intro j _
  exact ((continuousOn_iff_continuous_restrict.mp (hc j)).comp continuous_snd).smul
    ((f.comp (((O.op j).flip a).flip w)).continuous_of_finiteDimensional.comp hm)

#print axioms XuGap.NativeSchwartz.EquatorTime
#print axioms XuGap.NativeSchwartz.movingSites
#print axioms XuGap.NativeSchwartz.continuous_sites
#print axioms XuGap.NativeSchwartz.pair_at_time
#print axioms XuGap.NativeSchwartz.forecast_at_time
end XuGap.NativeSchwartz
