import GapAverage.Nodes
import GapFromTarget.Root
import TargetReconstruction.AverageInputs.Root
import TargetReconstruction.AverageInputs

/-!
# The mass gap from the average: the composition

Nothing here is about the lattice. `gapFromAverage_of` proves `GapFromAverage` from the statements of `Nodes.lean` and `SectorExpansion`.
-/

noncomputable section
open Complex MeasureTheory Filter GoT GoT.Theory LatticeGap LatticeDag.Action
open Paper (Space Field QuantumTheory IsChargeSequence)
open TargetReconstruction
open GapFromTarget (Names Frame Graded Gapped SuperYangMillsWithGap)
open GapAverage.Port (OperatorLaws MixtureLaws SectorExpansion)
open TargetReconstruction.Compose (Good Matches)
open scoped Topology InnerProductSpace SchwartzMap ComplexConjugate

namespace GapAverage

section
variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {o' : Ops (Field → ℂ)} {j : (Field → ℂ) →ₗ[ℂ] V} {d : Fin 4 → V →ₗ[ℂ] V}
  {δ δstar : Fin 2 → V →ₗ[ℂ] V} {z y w : ℂ}

/-- As `GapFromTarget.Compose.restrict`, with one logarithmic pair in place of all pairs. -/
theorem restrict {F : TargetReconstruction.Theory V} {Q Qstar : Fin 2 → F.domain →ₗ[ℂ] F.H} (S : GapFromTarget.Dictionary.Sector o d δ δstar F) (N : Names V)
    (gap : GoT.MassGap (S.theory j N)) (hw : w ≠ 0) (L : TargetLabels o o' j) (E : FieldLaws F j δ δstar z y w) (C : Charges o F j δ δstar z y Q Qstar)
    (h : LogarithmicPair (F.seen j)) (h' : WickDefect (F.seen j)) : ∃ U, (Good U ∧ Gapped U) ∧ Matches F j U := by
  have W := S.wightman
  have hΩ : ((⟨F.vacuum, W.vacuum_mem⟩ : F.domain) : F.H) = F.vacuum := rfl
  obtain ⟨U, i, R⟩ := Restrict.exists_inclusion (o' := o') L.rot W hΩ
  have W' := R.wightman L.star L.rot W hΩ
  have wt := targetWightman o' L.target U W' (R.unique hΩ S.unique) (Target.antisymmetric R E)
  have e : ∀ {k : ℕ} (l : Fin k → Field) x, U.toTarget.continued l x = (F.seen j).continued l x :=
    fun l x => R.continued (fun n => unit (l n)) x
  have eq {k : ℕ} (l : Fin k → Field) (f : (Fin k → Space) → ℂ) : U.toTarget.schwinger l f = (F.seen j).schwinger l f := by
    simp only [QuantumTheory.schwinger, e]
  refine ⟨U.toTarget, ⟨⟨wt, interactionFromPair _ wt ?_ ?_, Target.supersymmetry algebraNode R hΩ W W' S.unique hw L E C⟩,
    S.gapped j N gap U.toTarget i (R.vacuum.trans hΩ) (fun a ψ => R.poincare a 1 ψ) (fun ψ hψ => (R.up ⟨ψ, hψ⟩).2) W'.momentum_domain⟩, e⟩
  · unfold LogarithmicPair euclideanTwoPoint
    simp only [eq]
    exact h
  · unfold WickDefect
    simp only [eq]
    exact h'

/-- The expansion of the average holds in almost every sector, in each frame. -/
theorem expansion_of (hL : LawsNode) (hM : MixtureNode) (hE : ExpansionNode) (hS : SectorExpansion) {N : Names V} {T : TargetReconstruction.Theory V} (hT : Wightman o T)
    (rT : Regular T) (g : Graded o j d δ δstar N) {K : GoT.Theory} (fr : Nonempty (Frame o j d δ δstar N T K)) {S : Type} [MeasurableSpace S] {P : Measure S}
    {F : S → TargetReconstruction.Theory V} (dec : Decomposes o T hT P F) (same : ∀ᵐ s ∂P, ∀ v, Zero (F s) v ↔ Zero T v) {n m : ℕ} (e : K.ShortDistance n m) :
    ∀ᵐ s ∂P, ∀ K', Nonempty (Frame o j d δ δstar N (F s) K') → Nonempty (K'.ShortDistance n m) := by
  obtain ⟨E, av, frE⟩ := hM V o j d δ δstar N T hT rT K fr S P F dec same
  obtain ⟨l1, l2, l3⟩ := hL V o j d δ δstar N T K hT rT g fr
  let D : Decomposition K := { Λ := S, μ := P, prob := dec.prob, F := E }
  have ml : MixtureLaws D := ⟨av, by
    change ∀ᵐ s ∂P, OperatorLaws (E s).theory
    filter_upwards [frE] with s h
    exact (hL V o j d δ δstar N (F s) _ (dec.wightman s) (dec.regular s) g h).2.2⟩
  have k : ∀ᵐ s ∂P, ∃ S' : (E s).theory.ShortDistance n m, S'.c = e.c ∧ S'.D = e.D := hS K l1 l2 l3 D ml n m e
  filter_upwards [k, frE] with s ⟨S', _⟩ h K' h'
  exact hE V o j d δ δstar N (F s) _ K' (dec.wightman s) (dec.regular s) h h' n m ⟨S'⟩
end

/-- In almost every sector there is a target theory with a mass gap. -/
theorem targets (hR : RankNode) (hF : FrameNode) (hL : LawsNode) (hM : MixtureNode) (hE : ExpansionNode) (hH : HalfNode) (hC : ChargeNode) (hS : SectorExpansion)
    (X : GapAverageInputs) (T : TargetReconstruction.Theory X.V) (hT : Wightman X.o T) (hr : Regular T) (hc : Continues T X.G)
    (hn : ∀ v, IsNull X.G v → ∀ f, T.field v f = 0) {S : Type} [MeasurableSpace S] {P : Measure S} {F : S → TargetReconstruction.Theory X.V}
    (hd : Decomposes X.o T hT P F) : ∀ᵐ s ∂P, ∃ U, (Good U ∧ Gapped U) ∧ Matches (F s) X.j U := by
  obtain ⟨b, hb⟩ := X.countable
  haveI := hd.prob
  have rank : ∀ᵐ s ∂P, ∀ v, Zero (F s) v → IsNull X.G v := by
    filter_upwards [ae_all_iff.mpr fun n => hR X.V X.o X.G T hT hr hc hn ⟨b, hb⟩ S P F hd (X.names.dim n) (X.graded.finite n) (X.rank n)] with s h v hv
    obtain ⟨n, m⟩ := X.graded.top v
    exact h n v m hv
  have ker : ∀ᵐ s ∂P, ∀ v, Zero T v → Zero (F s) v := Laws.kernel hd hb
  have same : ∀ᵐ s ∂P, ∀ v, Zero (F s) v ↔ Zero T v := by
    filter_upwards [rank, ker] with s h1 h2 v
    exact ⟨fun h => hn v (h1 v h), h2 v⟩
  -- one sector with its charges
  have sec : ∀ᵐ s ∂P, ∃ A : GapFromTarget.Dictionary.Sector X.o X.d X.δ (fun α => X.o.adjointVariation (X.δ α)) (F s), ∃ Q Qstar,
      FieldLaws (F s) X.j X.δ (fun α => X.o.adjointVariation (X.δ α)) X.z X.y X.w ∧ Charges X.o (F s) X.j X.δ (fun α => X.o.adjointVariation (X.δ α)) X.z X.y Q Qstar ∧
      ∀ α h, IsChargeSequence h → ∀ ψ ∈ (F s).words Set.univ, ∀ χ ∈ (F s).words Set.univ,
        Tendsto (fun R => ⟪(ψ : (F s).H), (F s).field (X.j (current X.z X.y 3 (Fin.castAdd 2 α))) (h R) χ⟫_ℂ) atTop (𝓝 ⟪(ψ : (F s).H), A.Q α χ⟫_ℂ) := by
    filter_upwards [lawsNode X.V X.o X.o' X.G X.j X.d X.δ _ X.z X.y X.w T hT ⟨b, hb⟩ X.euclidean hc hn X.labels X.laws S P F hd,
      Laws.derivatives hd hb X.euclidean hc X.laws, hC X.toAverageInputs T hT hr hc hn S P F hd] with s laws der ⟨Q, Qstar, C, lim⟩
    obtain ⟨A, hA⟩ := GapFromTarget.Compose.sector (d := X.d) (hd.wightman s) (hd.regular s) (hd.unique s) laws C fun μ v f f' h ψ => by
      have e : Laws.partialTest μ f = f' := SchwartzMap.ext fun x => (h x).symm
      have := LinearMap.congr_fun (der μ v f) ψ
      rw [e] at this
      exact this
    refine ⟨A, Q, Qstar, laws, C, fun α h hh ψ hψ χ hχ => ?_⟩
    rw [hA α χ hχ]
    exact lim α h hh ψ hψ χ hχ
  -- the average in the frame of the gap theorem: its zero fields are those of one sector
  obtain ⟨K, fr⟩ : ∃ K, Nonempty (Frame X.o X.j X.d X.δ (fun α => X.o.adjointVariation (X.δ α)) X.names T K) := by
    obtain ⟨s, h, A, -⟩ := (same.and sec).exists
    exact hF X.V X.o X.j X.d X.δ _ X.names T hT hr (fun μ v hv => (h _).1 (A.null_der μ ((h v).2 hv))) (fun α v hv => (h _).1 (A.null_variation α ((h v).2 hv)))
      fun α v hv => (h _).1 (A.null_variation_star α ((h v).2 hv))
  obtain ⟨e⟩ := X.expansion T hT hr hc hn K fr
  filter_upwards [rank, ker, sec, expansion_of hL hM hE hS hT hr X.graded fr hd same e, interactionFromAverage X.V X.o X.G X.j T hT hc X.interaction S P F hd,
    X.curl T hT hr hc hn S P F hd, X.rotation_trivial T hT hr hc hn S P F hd, X.ring T hT hr hc hn S P F hd, X.condensate T hT hr hc hn S P F hd]
    with s rank ker ⟨A, Q, Qstar, laws, C, lim⟩ expansion inter curl rotation ring condensate
  have null : ∀ v, IsNull X.G v → v ∈ A.null := fun v h => ker v (hn v h)
  have fs : Nonempty (Frame X.o X.j X.d X.δ (fun α => X.o.adjointVariation (X.δ α)) X.names (F s) (A.theory X.j X.names)) := ⟨A.frame X.j X.names⟩
  refine restrict A X.names (GapFromTarget.gap (A.target X.j X.names) (A.steps X.j X.names X.labels X.graded (fun α => null _ (X.named.current α))
    (fun μ => null _ (X.named.axial_real μ)) (fun μ ν => null _ (X.named.stress_real μ ν)) lim)
    ⟨hH X.V X.o X.j X.d X.δ _ X.names T (F s) K _ fr fs ker (X.half T hT hr hc hn K fr), ?_, curl _ fs, rotation _ fs, expansion _ fs, ring _ fs, condensate _ fs⟩)
    X.laws.w_ne X.labels laws C inter.1 inter.2
  intro h
  refine X.trace_ne (rank _ (A.mem_null.1 ((Submodule.Quotient.mk_eq_zero A.null).1 ?_)))
  change A.null.mkQ _ = 0
  rw [map_sum]
  exact h

/-- **The root for the mass gap from the average**, from the nodes. -/
theorem gapFromAverage_of (hR : RankNode) (hF : FrameNode) (hL : LawsNode) (hM : MixtureNode) (hE : ExpansionNode) (hH : HalfNode) (hC : ChargeNode) (hS : SectorExpansion) :
    GapFromAverage := by
  rintro ⟨X⟩
  obtain ⟨T, hT, hr, hc, hn⟩ := reconstruction X.V X.o X.G X.euclidean
  obtain ⟨S, mS, P, F, hd⟩ := sectors X.V X.o T hT hr X.countable
  obtain ⟨U, hu, hm⟩ := GapFromTarget.Compose.chooseFamily (j := X.j) (fun U => Good U ∧ Gapped U) (targets hR hF hL hM hE hH hC hS X T hT hr hc hn hd)
  obtain ⟨N, a, β, Z, hpos, ha, hperiod, hβ, hz, hlim⟩ := limitNode X.V X.G X.j X.c X.N X.a X.β X.Z X.limit
  refine ⟨X.c, N, a, β, Z, S, mS, P, U, X.limit.cutoff, hpos, ha, hperiod, hβ, hz, hd.prob, hu.mono fun s h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩, ?_⟩
  intro k l f hf
  obtain ⟨hi, hav⟩ := TargetReconstruction.Compose.average hc hd hm l f hf
  refine ⟨hi, ?_⟩
  rw [hav]
  exact hlim k l f hf

end GapAverage
