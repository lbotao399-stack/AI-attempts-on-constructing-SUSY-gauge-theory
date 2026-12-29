import XuGap.NativeOriginalE4ActualSourcePacket948
import XuGap.NativeOriginalB7RootElimination948
import D4Bridge.PairedFifth
import D4Bridge.RefinedGap
import D4Bridge.RatioOdd

/-! The physical circles and the compact Ward locality of one sector give
both odd curl decays used by the E4 terminal theorem. The all-shell bounds
`OriginalE4OddShellBound851` are then not needed as separate premises. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ComplexConjugate InnerProductSpace ENNReal Classical
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 1200000

section chart
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    (C : MultipletChart Z F)
    [MeasurableSpace Λ] [IsTopologicalGroup Λ] [BorelSpace Λ]
    [LocallyCompactSpace Λ] [SecondCountableTopology Λ]

/-- Both odd curls of the current are `o(E ^ (9/2))` as compressed points. -/
theorem odd_curl_decay (B : SpinKinematics Z.action) (hb : C.axialCovariance B)
    (T : CapLift Z.action) (k : C.realTests) {v : ℂ} (hv : v ≠ 0)
    (w : WardLocality Z.fields) (c : PhysicalCircles C v) (z : WeylPair) :
    nativeE4CurlDecay C (F.rightHook.currentCurl z) ∧
      nativeE4CurlDecay C (F.leftHook.currentCurl z) := by
  obtain ⟨d,d'⟩ := c.both T k (S:=1)
  obtain ⟨r,r'⟩ := profile_pair T k
    (fun y hy he => refined_profile (fine_of_ward w) (Classical.choice (c y hy he)))
  have s := fixed_chiral C hv r r' z
  have q := core_curl_criterion C B hb hv d d' w z
  exact ⟨q.1.mp s.1,q.2.mp s.2⟩

/-- The E4 terminal theorem without the all-shell premises. -/
theorem NativeE4SourcePacket.terminal_of_circles {i : TripleIndex → ι}
    {B : SpinKinematics Z.action} {R : PointLorentz C B} (P : PointParity R)
    (Q : NativeE4SourcePacket C i) (norm : ActualNormalizedChart C 2 Q.E1.dagger)
    (T : CapLift Z.action) {v : ℂ} (hv : v ≠ 0) (c : PhysicalCircles C v) :
    OriginalD6PointDecay Z i ∧
    ∃ d : ℝ, 0<d ∧ J.HP d=0 ∧
      LinearMap.range (J.cut d).toLinearMap =
        Submodule.span ℂ ({(Z.fields.vacuum:H)} : Set H) ∧
      ∀ p ∈ jointSupport J.μ, p=0 ∨ d^2≤p.1^2-‖p.2‖^2 := by
  have h := odd_curl_decay C B R.current T norm.real hv Q.ward c
  exact ⟨nativeE4OddToDirectPoint C i Q.E1 (fun z => (h z).1) (fun z => (h z).2),
    nativeE4NormalizedTerminalFromOdd C i P Q.E1 norm T hv c
      (fun z => (h z).1) (fun z => (h z).2)⟩
end chart

section tagged
variable {H W L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [AddCommGroup W] [Module ℂ W] [Group L]
  [TopologicalSpace L] {S : JointSpectrum H}
  [MeasurableSpace L] [IsTopologicalGroup L] [BorelSpace L]
  [LocallyCompactSpace L] [SecondCountableTopology L]
  (Z : ContinuumSector S L (Bool×W))
  (K : ActualOperators8Labels Z.fields) (A : ActualFreeFZAnchors Z.fields)
  (L₀ : ActualFreeLabelClosure Z.fields)
  (e : ActualFaithfulFieldSpace Z.fields K A≃ₗ[ℂ]W)
  (hRead : ∀ f p v,(actualFaithfulPointMultiplet Z.fields K A).smear f p v =
    (Z.fields.smear (p,e v) f.val).act)
  (M : W →ₛₗ[starRingEnd ℂ] W)
  (hConj : ∀ p w,Z.fields.conjugate (p,w)=(p,M w))
  (hParity : ∀ i,Z.fields.parity i=i.1)

/-- The same conclusion on the faithful chart of the original tagged fields. -/
theorem tagged_terminal_of_circles {B : SpinKinematics Z.action}
    {R : PointLorentz (actualFaithfulChart Z K A L₀) B} (P : PointParity R)
    (norm : ActualNormalizedChart (actualFaithfulChart Z K A L₀) 2
      (nativeE4ActualSourcePacket Z K A L₀ e hRead M hConj hParity).E1.dagger)
    (T : CapLift Z.action) {v : ℂ} (hv : v ≠ 0)
    (c : PhysicalCircles (actualFaithfulChart Z K A L₀) v) :
    ∃ d : ℝ, 0<d ∧ S.HP d=0 ∧
      LinearMap.range (S.cut d).toLinearMap =
        Submodule.span ℂ ({(Z.fields.vacuum:H)} : Set H) ∧
      ∀ p ∈ jointSupport S.μ, p=0 ∨ d^2≤p.1^2-‖p.2‖^2 :=
  (NativeE4SourcePacket.terminal_of_circles _ P
    (nativeE4ActualSourcePacket Z K A L₀ e hRead M hConj hParity) norm T hv c).2
end tagged

section lines
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}
    [MeasurableSpace Λ] [IsTopologicalGroup Λ] [BorelSpace Λ]
    [LocallyCompactSpace Λ] [SecondCountableTopology Λ]
    {B : SpinKinematics Z.action}
    {G : SpinSlots 1 5 →ₗ[ℂ] V} (A : SpinMultiplet C B G)
    {Ω E₀ E₁ I : Type} [MeasurableSpace Ω]
    [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀] [FiniteDimensional ℂ E₀]
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [FiniteDimensional ℂ E₁]

omit [IsTopologicalGroup Λ] [BorelSpace Λ] [LocallyCompactSpace Λ]
    [SecondCountableTopology Λ] in
/-- The charge law read from the point Lorentz data, as in `lorentz_charge`. -/
theorem point_charge (R : PointLorentz C B) : B.chargeLaw := by
  intro g j i
  rw [R.charge]
  congr 1
  fin_cases j <;> simp [ContinuumSector.coreQ,spinEval,spinUnit,Pi.single_apply]

/-- The terminal conclusion from the two dotted collision lines at each
spatial unit direction. The circles are constructed, not assumed. -/
theorem NativeE4SourcePacket.terminal_of_lines {i : TripleIndex → ι}
    {R : PointLorentz C B} (P : PointParity R)
    (Q : NativeE4SourcePacket C i) (norm : ActualNormalizedChart C 2 Q.E1.dagger)
    (T : CapLift Z.action) {s one : V} {v : ℂ} (hv : v ≠ 0)
    (p : A.tensorFields) (hs : A.statistics) (ho : A.oddStatistics)
    (unit : ScalarIdentity F one) (hn : C.normalizedUnit one)
    (scalar : PointScalar F s) (scalarSpin : ∀ g, A.act g s=s)
    (hz : C.point s Z.fields.vacuum Z.fields.vacuum=v)
    (lines : ∀ w : Momentum, ‖w‖ = 1 → w 0 = 0 →
      ∃ (D : AngularExpansion Ω E₀ E₁) (S : DottedSpin V WeylPair)
        (P₀ : Separated I V) (K : UnitGradient D S P₀ (H →L[ℂ] H))
        (L : FinitePart) (n : ℕ) (a : CommonCollision A K L one v),
        (let x := (1/2:ℝ) • spatialPart w
         ∀ j, WilsonAlong J n (K.ray (spinUnit j))
           (C.logN x s (F.oneForm (spaceVector x) (spinUnit j)))) ∧ a.rays p w s) :
    ∃ d : ℝ, 0<d ∧ J.HP d=0 ∧
      LinearMap.range (J.cut d).toLinearMap =
        Submodule.span ℂ ({(Z.fields.vacuum:H)} : Set H) ∧
      ∀ p ∈ jointSupport J.μ, p=0 ∨ d^2≤p.1^2-‖p.2‖^2 :=
  (NativeE4SourcePacket.terminal_of_circles C P Q norm T hv
    (nativeOriginalB7_physicalCircles A p hs ho (point_charge R) T unit hn scalar scalarSpin hz lines)).2
end lines

#print axioms XuGap.NativeSchwartz.odd_curl_decay
#print axioms XuGap.NativeSchwartz.NativeE4SourcePacket.terminal_of_circles
#print axioms XuGap.NativeSchwartz.tagged_terminal_of_circles
#print axioms XuGap.NativeSchwartz.point_charge
#print axioms XuGap.NativeSchwartz.NativeE4SourcePacket.terminal_of_lines
end XuGap.NativeSchwartz
