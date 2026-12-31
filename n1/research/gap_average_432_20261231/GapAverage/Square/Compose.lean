import GapAverage.Square.Nodes
import GapAverage.Compose

/-!
# The last four clauses: the composition

`fourInSectors_of` proves `FourInSectors` from the statements of `Square/Nodes.lean` and from the steps that the first root uses too.
-/

noncomputable section
open Complex MeasureTheory Filter GoT GoT.Theory LatticeGap LatticeDag.Action
open Paper (Space Field IsChargeSequence)
open TargetReconstruction
open GapFromTarget (Names Frame Graded Named CurrentCurl)
open GapAverage.Port (OperatorLaws MixtureLaws SectorExpansion)
open scoped Topology InnerProductSpace SchwartzMap ComplexConjugate

namespace GapAverage

/-- **The sectors, before the four clauses are used**: they have the zero fields of the average, and each is a theory of the gap theorem with its charges.
The average has a frame. -/
theorem sectorData (hR : RankNode) (hF : FrameNode) (hC : ChargeNode) (X : TargetReconstruction.AverageInputs) (N : Names X.V)
    (g : Graded X.o X.j X.d X.δ (fun α => X.o.adjointVariation (X.δ α)) N) (nm : Named X.o X.G X.j N X.z X.y) (rk : ∀ n, FullRank X.o X.G (N.dim n))
    (T : TargetReconstruction.Theory X.V) (hT : Wightman X.o T) (hr : Regular T) (hc : Continues T X.G)
    (hn : ∀ v, IsNull X.G v → ∀ f, T.field v f = 0) {S : Type} [MeasurableSpace S] {P : Measure S} {F : S → TargetReconstruction.Theory X.V}
    (hd : Decomposes X.o T hT P F) :
    (∀ᵐ s ∂P, ∀ v, Zero (F s) v ↔ Zero T v) ∧
    (∀ᵐ s ∂P, ∃ K, Nonempty (Frame X.o X.j X.d X.δ (fun α => X.o.adjointVariation (X.δ α)) N (F s) K) ∧ GapFromTarget.Target K ∧ GapFromTarget.Steps K) ∧
    ∃ K, Nonempty (Frame X.o X.j X.d X.δ (fun α => X.o.adjointVariation (X.δ α)) N T K) := by
  obtain ⟨b, hb⟩ := X.countable
  haveI := hd.prob
  have rank : ∀ᵐ s ∂P, ∀ v, Zero (F s) v → IsNull X.G v := by
    filter_upwards [ae_all_iff.mpr fun n => hR X.V X.o X.G T hT hr hc hn ⟨b, hb⟩ S P F hd (N.dim n) (g.finite n) (rk n)] with s h v hv
    obtain ⟨n, m⟩ := g.top v
    exact h n v m hv
  have ker : ∀ᵐ s ∂P, ∀ v, Zero T v → Zero (F s) v := Laws.kernel hd hb
  have same : ∀ᵐ s ∂P, ∀ v, Zero (F s) v ↔ Zero T v := by
    filter_upwards [rank, ker] with s h1 h2 v
    exact ⟨fun h => hn v (h1 v h), h2 v⟩
  have sec : ∀ᵐ s ∂P, ∃ A : GapFromTarget.Dictionary.Sector X.o X.d X.δ (fun α => X.o.adjointVariation (X.δ α)) (F s),
      ∀ α h, IsChargeSequence h → ∀ ψ ∈ (F s).words Set.univ, ∀ χ ∈ (F s).words Set.univ,
        Tendsto (fun R => ⟪(ψ : (F s).H), (F s).field (X.j (current X.z X.y 3 (Fin.castAdd 2 α))) (h R) χ⟫_ℂ) atTop (𝓝 ⟪(ψ : (F s).H), A.Q α χ⟫_ℂ) := by
    filter_upwards [lawsNode X.V X.o X.o' X.G X.j X.d X.δ _ X.z X.y X.w T hT ⟨b, hb⟩ X.euclidean hc hn X.labels X.laws S P F hd,
      Laws.derivatives hd hb X.euclidean hc X.laws, hC X T hT hr hc hn S P F hd] with s laws der ⟨Q, Qstar, C, lim⟩
    obtain ⟨A, hA⟩ := GapFromTarget.Compose.sector (d := X.d) (hd.wightman s) (hd.regular s) (hd.unique s) laws C fun μ v f f' h ψ => by
      have e : Laws.partialTest μ f = f' := SchwartzMap.ext fun x => (h x).symm
      have := LinearMap.congr_fun (der μ v f) ψ
      rw [e] at this
      exact this
    refine ⟨A, fun α h hh ψ hψ χ hχ => ?_⟩
    rw [hA α χ hχ]
    exact lim α h hh ψ hψ χ hχ
  refine ⟨same, ?_, ?_⟩
  · filter_upwards [ker, sec] with s ker ⟨A, lim⟩
    have null : ∀ v, IsNull X.G v → v ∈ A.null := fun v h => ker v (hn v h)
    exact ⟨A.theory X.j N, ⟨A.frame X.j N⟩, A.target X.j N, A.steps X.j N X.labels g (fun α => null _ (nm.current α)) (fun μ => null _ (nm.axial_real μ))
      (fun μ ν => null _ (nm.stress_real μ ν)) lim⟩
  · obtain ⟨s, h, A, -⟩ := (same.and sec).exists
    exact hF X.V X.o X.j X.d X.δ _ N T hT hr (fun μ v hv => (h _).1 (A.null_der μ ((h v).2 hv))) (fun α v hv => (h _).1 (A.null_variation α ((h v).2 hv)))
      fun α v hv => (h _).1 (A.null_variation_star α ((h v).2 hv))

section
variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {j : (Field → ℂ) →ₗ[ℂ] V} {d : Fin 4 → V →ₗ[ℂ] V} {δ δstar : Fin 2 → V →ₗ[ℂ] V}

/-- The ring relation of the average holds in almost every sector, in each frame, with the same number. -/
theorem ring_of (hL : LawsNode) (hM : MixtureNode) (hG : RingNode) (hS : SectorExpansion) {N : Names V} {T : TargetReconstruction.Theory V} (hT : Wightman o T)
    (rT : Regular T) (g : Graded o j d δ δstar N) {K : GoT.Theory} (fr : Nonempty (Frame o j d δ δstar N T K)) {S : Type} [MeasurableSpace S] {P : Measure S}
    {F : S → TargetReconstruction.Theory V} (dec : Decomposes o T hT P F) (same : ∀ᵐ s ∂P, ∀ v, Zero (F s) v ↔ Zero T v) (e : K.ShortDistance 6 6) {ξ : ℂ}
    (r : RingAt K e ξ) : ∀ᵐ s ∂P, ∀ K', Nonempty (Frame o j d δ δstar N (F s) K') → ∃ S' : K'.ShortDistance 6 6, RingAt K' S' ξ := by
  obtain ⟨E, av, frE⟩ := hM V o j d δ δstar N T hT rT K fr S P F dec same
  obtain ⟨l1, l2, l3⟩ := hL V o j d δ δstar N T K hT rT g fr
  let D : Decomposition K := { Λ := S, μ := P, prob := dec.prob, F := E }
  have ml : MixtureLaws D := ⟨av, by
    change ∀ᵐ s ∂P, OperatorLaws (E s).theory
    filter_upwards [frE] with s h
    exact (hL V o j d δ δstar N (F s) _ (dec.wightman s) (dec.regular s) g h).2.2⟩
  have k : ∀ᵐ s ∂P, ∃ S' : (E s).theory.ShortDistance 6 6, S'.c = e.c ∧ S'.D = e.D := hS K l1 l2 l3 D ml 6 6 e
  filter_upwards [k, frE] with s ⟨S', hc, hD⟩ h K' h'
  refine hG V o j d δ δstar N (F s) _ K' (dec.wightman s) (dec.regular s) h h' S' ξ ?_
  unfold RingAt at r ⊢
  rw [hc, hD]
  exact r
end

/-- **The four clauses pass to almost every sector**, from the steps. -/
theorem fourInSectors_of (hR : RankNode) (hF : FrameNode) (hL : LawsNode) (hM : MixtureNode) (hH : HalfNode) (hC : ChargeNode) (hS : SectorExpansion)
    (hA : LabelsNode) (hG : RingNode) (hV : ValueNode) (hK : CondensateNode) (hP : PairNode) : FourInSectors := by
  intro X
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro T hT hr hc hn S _ P F hd
    obtain ⟨same, -, K, fr⟩ := sectorData hR hF hC X.toAverageInputs X.names X.graded X.named X.rank T hT hr hc hn hd
    filter_upwards [same] with s h K' fr'
    exact (hA X.V X.o X.j X.d X.δ _ X.names T (F s) K K' fr fr' h).1 (X.curl T hT hr hc hn K fr)
  · intro T hT hr hc hn S _ P F hd
    obtain ⟨same, -, K, fr⟩ := sectorData hR hF hC X.toAverageInputs X.names X.graded X.named X.rank T hT hr hc hn hd
    filter_upwards [same] with s h K' fr'
    exact (hA X.V X.o X.j X.d X.δ _ X.names T (F s) K K' fr fr' h).2 (X.rotation_trivial T hT hr hc hn K fr)
  · intro T hT hr hc hn S _ P F hd
    obtain ⟨same, -, K, fr⟩ := sectorData hR hF hC X.toAverageInputs X.names X.graded X.named X.rank T hT hr hc hn hd
    obtain ⟨e, ξ, r⟩ := X.ring T hT hr hc hn K fr
    filter_upwards [ring_of hL hM hG hS hT hr X.graded fr hd same e r] with s h K' fr'
    obtain ⟨S', r'⟩ := h K' fr'
    exact ⟨S', ξ, r'⟩
  · intro T hT hr hc hn S _ P F hd
    haveI := hd.prob
    obtain ⟨same, sec, K, fr⟩ := sectorData hR hF hC X.toAverageInputs X.names X.graded X.named X.rank T hT hr hc hn hd
    obtain ⟨e, ξ, r⟩ := X.ring T hT hr hc hn K fr
    have val : ∀ᵐ s ∂P, ∃ K', Nonempty (Frame X.o X.j X.d X.δ (fun α => X.o.adjointVariation (X.δ α)) X.names (F s) K') ∧
        ∃ v : ℂ, v ^ 2 = ξ ∧ (∀ h : GoT.Test, ⟪(K'.Ω : K'.H), (K'.field K'.φ h K'.Ω : K'.H)⟫_ℂ = v * ∫ x, h x) ∧
          ∀ f g : GoT.Test, ⟪(K'.Ω : K'.H), (K'.field K'.φ f (K'.field K'.φ g K'.Ω) : K'.H)⟫_ℂ = v ^ 2 * (∫ x, f x) * ∫ x, g x := by
      filter_upwards [same, sec, ring_of hL hM hG hS hT hr X.graded fr hd same e r] with s h ⟨K', fr', t, st⟩ ring
      obtain ⟨S', r'⟩ := ring K' fr'
      exact ⟨K', fr', hV K' t st (hH X.V X.o X.j X.d X.δ _ X.names T (F s) K K' fr fr' (fun v => (h v).2) (X.half T hT hr hc hn K fr)) S' ξ r'⟩
    -- the number is not zero, because the two-point function of the average is the average of the squares
    have ne : ξ ≠ 0 := by
      rintro rfl
      obtain ⟨x, hx, h⟩ := X.condensate
      have ord : ∀ i k : Fin 2, i < k → x k 3 < x i 3 := by
        intro i k ik
        obtain ⟨rfl, rfl⟩ : i = 0 ∧ k = 1 := by revert i k; decide
        exact hx
      refine h ?_
      have m := Wick.euclidean_mem (y := x) ord
      rw [← hc 2 _ x ord, ← (hd.average _ _ m).2]
      refine (integral_congr_ae ?_).trans (integral_zero _ _)
      filter_upwards [val] with s ⟨K', fr', v, hv, _, two⟩
      exact hP X.V X.o X.j X.d X.δ _ X.names (F s) K' (hd.wightman s) (hd.regular s) fr' (fun f g => by rw [two, hv, zero_mul, zero_mul]) _ m
    filter_upwards [val] with s ⟨K₀, fr₀, v, hv, one, _⟩ K' fr'
    refine hK X.V X.o X.j X.d X.δ _ X.names (F s) K₀ K' (hd.wightman s) (hd.regular s) fr₀ fr' ⟨v, ?_, one⟩
    rintro rfl
    exact ne (by rw [← hv]; ring)

/-- **The root for the mass gap with all inputs about the average.** -/
theorem gapFromAllAverage_of (h : FourInSectors) (g : GapFromAverage) : GapFromAllAverage := fun ⟨X⟩ => g ⟨X.toGapAverage h⟩

end GapAverage
