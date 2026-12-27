import XuGap.ConeSpin

/-!
# Longitudinal spectral amplitudes on the entire null cone
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
    {μ : Measure Momentum} [SigmaFinite μ]
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {J : Momentum → WeylPair →ₗ[ℂ] WeylPair →ₗ[ℂ] Y}
    {a : SpectralOrbit G μ (axialWeight J)}
    (b : SpinCover a) (η : Measure G) [SFinite η] [η.IsMulLeftInvariant] [NeZero η]

include η b in
theorem SpinCover.longitudinal :
    ∀ᵐ k ∂μ, massPolynomial k = 0 → ∀ w u z : WeylPair,
      J k (nullRow k w) z = 0 ∧ J k u (conj (nullRow k w)) = 0 := by
  filter_upwards [a.stabilizer η] with k hs
  intro hk w u z
  have j (x y : WeylPair) : J k (shear k w x) y = 0 ∧ J k x (dottedMap (shear k w) y) = 0 := by
    apply shear_separate (shear_twice k w) _ x y
    intro t
    obtain ⟨g,hg,ht⟩ := b.null_rotation hk w t
    obtain ⟨c,hc,h⟩ := hs g hg
    refine ⟨c,hc,fun v r => ?_⟩
    have e := h (v,r)
    rw [ht] at e
    exact e
  by_cases h : ∃ v, momentumPair k v w ≠ 0
  · obtain ⟨v,hv⟩ := h
    have l := (j v z).1
    have r := (j u (conj v)).2
    change J k (momentumPair k v w • nullRow k w) z = 0 at l
    rw [map_smul,LinearMap.smul_apply] at l
    rw [shear_dotted,← momentumPair_conj,map_smul] at r
    exact ⟨(smul_eq_zero.mp l).resolve_left hv,
      (smul_eq_zero.mp r).resolve_left (by simpa using hv)⟩
  push_neg at h
  have n : nullRow k w = 0 := by
    ext i
    fin_cases i <;> simp [nullRow,h]
  simp [n]

def axialCurlsVanish (k : Momentum) (J : WeylPair →ₗ[ℂ] WeylPair →ₗ[ℂ] Y) : Prop :=
  ∀ z : WeylPair,
    (momentumPair k (spinUnit 0) z • J (spinUnit 1) z -
     momentumPair k (spinUnit 1) z • J (spinUnit 0) z = 0) ∧
    (momentumPair k z (spinUnit 0) • J z (spinUnit 1) -
     momentumPair k z (spinUnit 1) • J z (spinUnit 0) = 0)

theorem nullRow_decompose (k : Momentum) (w : WeylPair) :
    nullRow k w = momentumPair k (spinUnit 0) w • spinUnit 1 -
      momentumPair k (spinUnit 1) w • spinUnit 0 := by
  ext i
  fin_cases i <;> simp [nullRow,spinUnit,Pi.single_apply]

theorem nullRow_conjugate (k : Momentum) (w : WeylPair) :
    conj (nullRow k (conj w)) = momentumPair k w (spinUnit 0) • spinUnit 1 -
      momentumPair k w (spinUnit 1) • spinUnit 0 := by
  have h (i : Fin 2) : conj (momentumPair k (spinUnit i) (conj w)) =
      momentumPair k w (spinUnit i) := by
    rw [momentumPair_conj,starRingEnd_self_apply]
    have e : conj (spinUnit i) = spinUnit i := by ext j; simp [spinUnit,Pi.single_apply]
    rw [e]
  have q (i : Fin 2) : conj (spinUnit i) = spinUnit i := by ext j; simp [spinUnit,Pi.single_apply]
  have d (c : ℂ) (v : WeylPair) : conj (c • v) = conj c • conj v := by ext i; simp
  rw [nullRow_decompose,map_sub,d,d,h,h,q,q]

include η b in
theorem SpinCover.curls :
    ∀ᵐ k ∂μ, massPolynomial k = 0 → axialCurlsVanish k (J k) := by
  filter_upwards [b.longitudinal η] with k hk
  intro hm z
  have l := (hk hm z z z).1
  have r := (hk hm (conj z) z z).2
  rw [nullRow_decompose,map_sub,LinearMap.sub_apply,map_smul,map_smul,
    LinearMap.smul_apply,LinearMap.smul_apply] at l
  rw [nullRow_conjugate,map_sub,map_smul,map_smul] at r
  exact ⟨l,r⟩

#print axioms XuGap.SpinCover.longitudinal
#print axioms XuGap.nullRow_decompose
#print axioms XuGap.nullRow_conjugate
#print axioms XuGap.SpinCover.curls

end XuGap
