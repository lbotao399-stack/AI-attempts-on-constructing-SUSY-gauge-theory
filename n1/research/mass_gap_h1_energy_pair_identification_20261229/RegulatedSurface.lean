import EnergyPair.TagTables
import EnergyPair.SignedSurface

/-!
# Exact regulated formulation of the signed surface assumption

Only the required scalar entries and their convergence on the same
law are requested. Exchange of labels never interchanges the sites.
No separate decay estimate on either order occurs in the result.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap.EnergyPair

set_option maxHeartbeats 1000000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H}
    {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ]
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    (C : MultipletChart Z F)
variable {I : Type*} {L : Filter I}

variable {x : Spatial} {N : Family I ι} {D : Probes J} {T : Tables I V ι}

def scalarTail (L : Filter I) (T : Tables I V ι) (name : Bool → V → ι)
    (x : Spatial) (N : Family I ι) (K : ℝ → V) : Prop :=
  ∃ (m : ℕ) (b δ : ℝ), 0 < δ ∧ ∀ᶠ t in atTop,
    ∃ (σ : ℝ) (h : 0 < σ) (φ : ContDiffBump (0:ℝ)),
      6*(σ+φ.rOut) < ‖Real.exp (-t) • (-x) - Real.exp (-t) • x‖ ∧
      wordTest L T.origin (N (-t) σ h) (name false (K t)) (name true (K t)) m
        (b * Real.exp (-δ*t))

theorem scalar_tail_iff [L.NeBot] (d : ReadsGram Z L T) (w : Captures Z L x N D)
    (K : ℝ → V) : scalarTail L T C.label x N K ↔ signedTail C x D K := by
  constructor
  · rintro ⟨m,b,δ,hδ,h⟩
    refine ⟨m,b,δ,hδ,h.mono fun t ht => ?_⟩
    obtain ⟨σ,a,φ,hs,p⟩ := ht
    exact ⟨σ,a,φ,hs,(word_test_iff Z d (w _ _ _ φ hs) _ _ _ _).mp p⟩
  · rintro ⟨m,b,δ,hδ,h⟩
    refine ⟨m,b,δ,hδ,h.mono fun t ht => ?_⟩
    obtain ⟨σ,a,φ,hs,p⟩ := ht
    exact ⟨σ,a,φ,hs,(word_test_iff Z d (w _ _ _ φ hs) _ _ _ _).mpr p⟩

variable {α : Type} {G : SphereFlows α} {ρ : SphereLaw}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : AngleModes ρ G E) (O : WilsonTable E V)

variable {C} [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    (Y : SpecialTensor R)

/-- Only convergence is required here. The quantitative bounds are
    separately listed in FiniteSurface. -/
structure Registered (Y : SpecialTensor R) (s : V) (L : Filter I) (T : Tables I V ι) : Prop where
  gram : ReadsGram Z L T
  oneForm : ∀ ω : UnitSphere₃, ω.val 0 = 0 → ∀ i : Fin 2,
    Both C L T (halfSite ω) s (F.oneForm (spaceVector (halfSite ω)) (spinUnit i))
  ray : ∀ ω : UnitSphere₃, ω.val 0 = 0 → ∀ u, spinRay u 0 = 1 → ⟪ω.val,spinRay u⟫_ℝ = 0 →
    Both C L T (halfSite ω) s (F.rayCurrent u)
  primitive : ∀ ω : UnitSphere₃, ω.val 0 = 0 → ∀ u, spinRay u 0 = 1 → ⟪ω.val,spinRay u⟫_ℝ = 0 →
    Both C L T (halfSite ω) s (Y.primitive u (halfSite ω)) ∧
    Both C L T (halfSite ω) (F.rayCurrent u) (F.oneForm (spaceVector (halfSite ω)) (conj u))

structure FiniteSurface (Y : SpecialTensor R) (A : AngleModes ρ G E)
    (O : WilsonTable E V) (s : V) (L : Filter I) (T : Tables I V ι) : Prop where
  local_c : O.integrable
  gradient : ∀ ω : UnitSphere₃, ω.val 0 = 0 → ∀ i : Fin 2,
    let x := halfSite ω
    let v := F.oneForm (spaceVector x) (spinUnit i)
    scalarTail L T C.label x (T.gradient x s v) (O.gradientAt A ω s v)
  current : ∀ ω : UnitSphere₃, ω.val 0 = 0 → ∀ u, spinRay u 0 = 1 → ⟪ω.val,spinRay u⟫_ℝ = 0 →
    scalarTail L T C.label (halfSite ω) (T.current (halfSite ω) s (F.rayCurrent u))
      (O.rayValue A ω s (F.rayCurrent u))
  curl : ∀ ω : UnitSphere₃, ω.val 0 = 0 → ∀ u, spinRay u 0 = 1 → ⟪ω.val,spinRay u⟫_ℝ = 0 →
    let x := halfSite ω
    let a := F.rayCurrent u
    let v := F.oneForm (spaceVector x) (conj u)
    let b := Y.primitive u x
    scalarTail L T C.label x (T.curl x s a v b) (O.curlAt A ω s a v b)

theorem registered_iff [L.NeBot] (s : V) (h : Registered Y s L T) :
    FiniteSurface Y A O s L T ↔ SurfaceRemainders Y A O s := by
  refine Iff.trans ?_ (surface_iff A O Y s)
  constructor
  · intro w
    refine ⟨w.local_c, ?_, ?_, ?_⟩
    · intro ω hw i
      exact (scalar_tail_iff C h.gram (h.oneForm ω hw i).gradient _).mp (w.gradient ω hw i)
    · intro ω hw u hu hp
      exact (scalar_tail_iff C h.gram (h.ray ω hw u hu hp).current _).mp
        (w.current ω hw u hu hp)
    · intro ω hw u hu hp
      obtain ⟨e,f⟩ := h.primitive ω hw u hu hp
      exact (scalar_tail_iff C h.gram (e.curl f) _).mp (w.curl ω hw u hu hp)
  · intro w
    refine ⟨w.local_c, ?_, ?_, ?_⟩
    · intro ω hw i
      exact (scalar_tail_iff C h.gram (h.oneForm ω hw i).gradient _).mpr (w.gradient ω hw i)
    · intro ω hw u hu hp
      exact (scalar_tail_iff C h.gram (h.ray ω hw u hu hp).current _).mpr
        (w.current ω hw u hu hp)
    · intro ω hw u hu hp
      obtain ⟨e,f⟩ := h.primitive ω hw u hu hp
      exact (scalar_tail_iff C h.gram (e.curl f) _).mpr (w.curl ω hw u hu hp)

#print axioms XuGap.EnergyPair.scalarTail
#print axioms XuGap.EnergyPair.scalar_tail_iff
#print axioms XuGap.EnergyPair.Registered
#print axioms XuGap.EnergyPair.FiniteSurface
#print axioms XuGap.EnergyPair.registered_iff

end XuGap.EnergyPair
