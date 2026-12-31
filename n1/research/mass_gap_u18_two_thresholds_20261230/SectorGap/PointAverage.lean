import Recon.Proof.TubeFunction
import SchwartzKernel.Leaves

/-!
# Averaging at an individual point of the tube

Retain the common Schwartz kernel before integration against Euclidean
profiles in Recon.tubeCore_of_nodes. Apply the compact-word approximation
argument of LatticeDag.Sectors.sectorContinuation_of_leaves at that one
kernel. Only the mixed Hilbert norm enters the estimate. No sector-wise
pointwise bound or uniformity in the approach to the boundary is required.
-/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology
open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeDag.Sectors
open LatticeDag.FieldNodes Recon

namespace SectorGap.Point

/-- The test is fixed before the theory and its labels. -/
def Universal : Prop :=
  ∀ n : ℕ, ∃ R : (Fin (n + 1) → Fin 4 → ℂ) → 𝓢(Fin (n + 1) → E4, ℂ),
    ∀ T : Theory, Recon.Core T → ∀ (V : Fin (n + 1) → T.L)
      (Φ : 𝓢(Fin (n + 1) → E4, ℂ) →L[ℂ] T.H),
        IsSmearing T V Φ → Continues T V (fun z => ⟪(T.Ω : T.H), Φ (R z)⟫_ℂ)

theorem universal_of (hP : ProductFunction) (hX : Exchange) (hK : Kernels) (hS : CommonShift)
    (hN : Insertion) (hL : ChainLimit) : Universal := by
  letI : MeasurableSpace E4 := EuclideanSpace.instMeasurableSpaceReal (Fin 4)
  intro n
  obtain ⟨β, β1, κ, hκ, ρ, ρ1, hR⟩ := hK
  obtain ⟨R, _, dR, bR⟩ := hR n
  refine ⟨R, fun T hT V Φ hΦ => ?_⟩
  let w : 𝓢(Fin (n + 1) → E4, ℂ) →L[ℂ] ℂ := (innerSL ℂ (T.Ω : T.H)).comp Φ
  have hw (P) : w P = ⟪(T.Ω : T.H), Φ P⟫_ℂ := rfl
  refine ⟨dR w, fun h hh => ?_⟩
  · obtain ⟨P, hPx⟩ := hP (n + 1) h
    have key (ε : ℝ) (ε0 : 0 < ε) : ∫ x : Fin (n + 1) → E4, w (R (bd x ε)) * ∏ j, h j (x j) =
        ⟪(T.Ω : T.H), (chain T n V h fun _ => κ ε : T.H)⟫_ℂ := by
      have a (x : Fin (n + 1) → E4) : w (R (bd x ε)) * ∏ j, h j (x j) = P x * w (tr x (R (bd 0 ε))) := by
        rw [boundary_shift bR ε0 x, hw, hS T hT V Φ hΦ, ← hw, hPx, mul_comm]
      simp only [a]
      rw [hX (n + 1) w P (R (bd 0 ε)), ← hN T hT n V h (fun _ => κ ε) ρ ρ1]
      refine integral_congr_ae (Eventually.of_forall fun a => ?_)
      have e := hΦ (fun j => SchwartzMap.compSubConstCLM ℂ (a j) (h j)) (tr a P) fun x => by
        simp only [SchwartzMap.compSubConstCLM_apply, hPx, Pi.sub_apply]
      have b := bR ε ε0 0 a
      change R (bd 0 ε) a = _ at b
      simp only [hw, e, b, Pi.zero_apply, sub_zero]
    have lim := (hL T hT β κ β1 hκ n V h 0)
    simp only [PoincareRep.energy, pow_zero, Module.End.one_apply] at lim
    refine (((innerSL ℂ (T.Ω : T.H)).continuous.tendsto _).comp lim).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε ε0
    exact (key ε ε0).symm

theorem universal : Universal :=
  universal_of productFunction (exchange_of familyIntegral shiftFamily)
    (kernels_of_nodes (expFamily_of expFactor) cutoff coneDecay transform attach) commonShift
    (insertion_of productFunction attach shiftFamily) (chainLimit_of damping)

variable {T : Theory} {D : Decomposition T}

theorem smear_average (dense : ProductsDense) (hT : Operators T) (hD : Decomposes D)
    {k : ℕ} (V : Fin k → T.L) {Φ : 𝓢(Fin k → E4, ℂ) →L[ℂ] T.H} (hΦ : IsSmearing T V Φ)
    (Φa : ∀ a : D.Λ, 𝓢(Fin k → E4, ℂ) →L[ℂ] (D.F a).H)
    (hΦa : ∀ a, Operators (D.F a).theory → IsSmearing (D.F a).theory V (Φa a))
    (f : 𝓢(Fin k → E4, ℂ)) :
    Integrable (fun a => ⟪((D.F a).Ω : (D.F a).H), Φa a f⟫_ℂ) D.μ ∧
    ∫ a, ⟪((D.F a).Ω : (D.F a).H), Φa a f⟫_ℂ ∂D.μ = ⟪(T.Ω : T.H), Φ f⟫_ℂ := by
  classical
  -- the functional on products
  let one : Combo T := Finsupp.single [] 1
  have one_mem : one ∈ cpt T := Finsupp.single_mem_supported ℂ _ (by intro p hp; simp at hp)
  have vone (F : Sector T) : vec F one = F.Ω := by
    simp [one, vec_single, LatticeDag.Sectors.word]
  have onP {P} (hP : P ∈ Submodule.span ℂ (products k)) :
      Integrable (fun a => ⟪((D.F a).Ω : (D.F a).H), Φa a P⟫_ℂ) D.μ ∧
      ∫ a, ⟪((D.F a).Ω : (D.F a).H), Φa a P⟫_ℂ ∂D.μ = ⟪(T.Ω : T.H), Φ P⟫_ℂ ∧
      ∀ ε > 0, ‖Φ P‖ ≤ ε → ∫ a, ‖⟪((D.F a).Ω : (D.F a).H), Φa a P⟫_ℂ‖ ∂D.μ ≤ ε := by
    obtain ⟨X, hX, eX⟩ := combo_of_span V hP
    have eT : Φ P = _ := eX (whole T) Φ hΦ
    have e : ∀ᵐ a ∂D.μ, Φa a P = (vec (D.F a) X : (D.F a).H) :=
      hD.operators.mono fun a ha => eX (D.F a) _ (hΦa a ha)
    obtain ⟨i, I⟩ := average hT.fields hD.average (good_fields hD) hX one_mem
    obtain ⟨i2, I2⟩ := average_sq hT.fields hD.average (good_fields hD) hX
    simp only [vone] at i I
    have e' : (fun a => ⟪((D.F a).Ω : (D.F a).H), Φa a P⟫_ℂ) =ᵐ[D.μ]
        fun a => ⟪((D.F a).Ω : (D.F a).H), (vec (D.F a) X : (D.F a).H)⟫_ℂ :=
      e.mono fun a ha => by simp only [ha]
    refine ⟨i.congr e'.symm, ?_, fun ε ε0 le => ?_⟩
    · rw [integral_congr_ae e', I, eT]
    · have b : ∀ᵐ a ∂D.μ, ‖⟪((D.F a).Ω : (D.F a).H), Φa a P⟫_ℂ‖ ≤
          (2 * ε)⁻¹ * ‖(vec (D.F a) X : (D.F a).H)‖ ^ 2 + ε / 2 := by
        filter_upwards [e, hD.operators] with a ha hb
        rw [ha]
        refine (norm_inner_le_norm _ _).trans ?_
        rw [show ‖((D.F a).Ω : (D.F a).H)‖ = 1 from hb.fields.vacuum_norm, one_mul]
        generalize ‖(vec (D.F a) X : (D.F a).H)‖ = x
        have : (2 * ε)⁻¹ * x ^ 2 + ε / 2 - x = (2 * ε)⁻¹ * (x - ε) ^ 2 := by field_simp; ring
        have : 0 ≤ (2 * ε)⁻¹ * (x - ε) ^ 2 := by positivity
        linarith
      refine (integral_mono_ae (i.congr e'.symm).norm ((i2.const_mul _).add (integrable_const _)) b).trans ?_
      change ∫ a, ((2 * ε)⁻¹ * ‖(vec (D.F a) X : (D.F a).H)‖ ^ 2 + ε / 2) ∂D.μ ≤ ε
      rw [integral_add (i2.const_mul _) (integrable_const _), integral_const_mul, I2, integral_const]
      rw [eT] at le
      simp only [measureReal_univ_eq_one, one_smul]
      calc _ ≤ (2 * ε)⁻¹ * ε ^ 2 + ε / 2 := by gcongr
        _ = ε := by field_simp; ring
  obtain ⟨p, hp, lim⟩ := mem_closure_iff_seq_limit.mp (dense k f)
  have key := limit_average (μ := D.μ) (u := fun n a => ⟪((D.F a).Ω : (D.F a).H), Φa a (p n)⟫_ℂ)
    (v := fun a => ⟪((D.F a).Ω : (D.F a).H), Φa a f⟫_ℂ) (c := ⟪(T.Ω : T.H), Φ f⟫_ℂ)
    (fun n => (onP (hp n)).1)
    (Eventually.of_forall fun a => tendsto_const_nhds.inner (((Φa a).continuous.tendsto _).comp lim))
    (by
      simp only [fun n => (onP (hp n)).2.1]
      exact tendsto_const_nhds.inner ((Φ.continuous.tendsto _).comp lim))
    (fun ε ε0 => by
      have c := ((Φ.continuous.tendsto _).comp lim).cauchySeq
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp c ε ε0
      refine ⟨N, fun n hn m hm => ?_⟩
      have := (onP (Submodule.sub_mem _ (hp n) (hp m))).2.2 ε ε0 (by
        rw [map_sub, ← dist_eq_norm]; exact (hN n hn m hm).le)
      simpa only [map_sub, inner_sub_right] using this)
  exact key

/-- Continuation and disintegration commute at each interior point.
The sector functions here may be any continuations of the right words. -/
theorem average_at (hT : Operators T) (hD : Decomposes D) {n : ℕ}
    {V : Fin (n + 1) → T.L} {W : (Fin (n + 1) → Fin 4 → ℂ) → ℂ} (hW : Continues T V W)
    {G : D.Λ → (Fin (n + 1) → Fin 4 → ℂ) → ℂ}
    (hG : ∀ᵐ a ∂D.μ, Continues (D.F a).theory V (G a)) {z} (hz : z ∈ tube (n + 1)) :
    Integrable (fun a => G a z) D.μ ∧ (∫ a, G a z ∂D.μ) = W z := by
  classical
  obtain ⟨R,r⟩ := universal n
  obtain ⟨Φ,hΦ⟩ := SchwartzKernel.jointSmearing T hT.fields _ V
  have ex (a : D.Λ) : ∃ Φa : 𝓢(Fin (n + 1) → E4, ℂ) →L[ℂ] (D.F a).H,
      Operators (D.F a).theory → IsSmearing (D.F a).theory V Φa := by
    by_cases o : Operators (D.F a).theory
    · obtain ⟨Φa,h⟩ := SchwartzKernel.jointSmearing _ o.fields _ V
      exact ⟨Φa,fun _ => h⟩
    exact ⟨0, fun h => absurd h o⟩
  choose Φa hΦa using ex
  obtain ⟨i,a⟩ := smear_average SchwartzKernel.productsDense hT hD V hΦ Φa hΦa (R z)
  have same : (fun a => G a z) =ᵐ[D.μ]
      (fun a => ⟪((D.F a).Ω : (D.F a).H), Φa a (R z)⟫_ℂ) := by
    filter_upwards [hG,hD.operators] with a g o
    exact tubeUnique _ _ _ _ _ g
      (r _ (Recon.Core.of_fields o.fields o.relativity.spectrum) V _ (hΦa a o)) hz
  refine ⟨i.congr same.symm, (integral_congr_ae same).trans (a.trans ?_)⟩
  exact tubeUnique _ _ _ _ _ (r _ (Recon.Core.of_fields hT.fields hT.relativity.spectrum) V Φ hΦ) hW hz

end SectorGap.Point

#print axioms SectorGap.Point.universal
#print axioms SectorGap.Point.smear_average
#print axioms SectorGap.Point.average_at
