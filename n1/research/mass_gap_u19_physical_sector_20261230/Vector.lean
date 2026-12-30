import PhysicalSector.Reflection
import Recon.Compose.Tube
import Recon.Proof.PointPairing
import Recon.Proof.TubeContinuation

/-! The reflected square of a positive-time test, of arbitrary length,
is a Hilbert norm squared in the individual sector. -/

noncomputable section
open Filter MeasureTheory GoT LatticeGap Recon
open scoped InnerProductSpace ComplexConjugate Topology
attribute [-instance] SchwartzKernel.instMeasurableSpacePts
namespace PhysicalSector

variable {k : ℕ} {T : Theory} {f : Fin k → Test}

theorem prod_later (hf : Later f) (x : Fin k → E4) (hx : ∏ j, f j (x j) ≠ 0) :
    x ∈ Recon.later k := by
  have h (j) : x j ∈ tsupport (f j) :=
    subset_tsupport _ fun h0 => hx (Finset.prod_eq_zero (Finset.mem_univ j) h0)
  exact ⟨fun i j hij => hf.1.2 i j hij _ (h i) _ (h j), fun j => hf.2 j _ (h j)⟩

theorem continuous_test {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (hf : Later f) {a : (Fin k → Fin 4 → ℂ) → H}
    (ha : ContinuousOn a (tubeP k)) :
    Continuous fun x : Fin k → E4 => (∏ j, f j (x j)) • a (euclid x) := by
  have c : Continuous fun x : Fin k → E4 => ∏ j, f j (x j) :=
    continuous_finset_prod _ fun j _ => (f j).continuous.comp (continuous_apply j)
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases hx : x ∈ Recon.later k
  · exact c.continuousAt.smul ((ha.comp Recon.euclid_cont.continuousOn
      (show Set.MapsTo euclid (Recon.later k) (tubeP k) from fun _ => euclid_memP)).continuousAt
        ((later_open _).mem_nhds hx))
  · let K := Set.univ.pi fun j => tsupport (f j)
    have cl : IsCompact K := isCompact_univ_pi fun j => (hf.1.1 j).isCompact
    have out : x ∈ Kᶜ := fun h => hx
      ⟨fun i j hij => hf.1.2 i j hij _ (h i trivial) _ (h j trivial),
        fun j => hf.2 j _ (h j trivial)⟩
    refine (continuousAt_const (y := (0 : H))).congr ?_
    filter_upwards [cl.isClosed.isOpen_compl.mem_nhds out] with y hy
    have z : ∏ j, f j (y j) = 0 := by
      refine Classical.byContradiction (fun hne => ?_)
      apply hy
      intro j _
      exact subset_tsupport _ fun h0 => hne (Finset.prod_eq_zero (Finset.mem_univ j) h0)
    simp [z]

theorem norm_integral {X H : Type} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasureSpace X] [BorelSpace X] [SigmaFinite (volume : Measure X)]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {u : X → H} (c : Continuous u) (i : Integrable u) :
    (∫ p : X × X, ⟪u p.1, u p.2⟫_ℂ) = ((‖∫ x, u x‖ ^ 2 : ℝ) : ℂ) := by
  have pi : Integrable (fun p : X × X => ⟪u p.1, u p.2⟫_ℂ) (volume.prod volume) := by
    refine (i.norm.mul_prod i.norm).mono' ?_ (Eventually.of_forall fun p => norm_inner_le_norm _ _)
    exact ((c.comp continuous_fst).inner (c.comp continuous_snd)).aestronglyMeasurable
  rw [Measure.volume_eq_prod, integral_prod _ pi]
  have e (x : X) : ∫ y, ⟪u x, u y⟫_ℂ = ⟪u x, ∫ y, u y⟫_ℂ := integral_inner i _
  simp only [e]
  have d : ∫ x, ⟪u x, ∫ y, u y⟫_ℂ = conj (∫ x, ⟪∫ y, u y, u x⟫_ℂ) := by
    rw [← integral_conj]
    exact integral_congr_ae (Eventually.of_forall fun x => (inner_conj_symm _ _).symm)
  rw [d, integral_inner i, inner_conj_symm, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

theorem vector (op : Operators T) (hf : Later f) {V : Fin k → T.L}
    {F : (Fin k → Fin 4 → ℂ) → ℂ} {G : (Fin (k+k) → Fin 4 → ℂ) → ℂ}
    (hF : Continues T V F) (hG : Continues T (reflected T.star V) G) :
    ∃ v : T.H, (∫ x : Fin k → E4, F (euclid x) * ∏ j, f j (x j)) = ⟪(T.Ω : T.H), v⟫_ℂ ∧
      (∫ z : Fin (k+k) → E4, G (euclid z) * ∏ j, reflected adjoint f j (z j)) =
        ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  have core := Core.of_fields op.fields op.relativity.spectrum
  obtain ⟨κ, hκ⟩ := heatExists
  obtain ⟨A, hA, _⟩ := allPointVectors T core κ hκ
  choose W hW eq _shift using boundary T core κ hκ A hA
  let u (x : Fin k → E4) := (∏ j, f j (x j)) • (A k V (euclid x) : T.H)
  have c : Continuous u := continuous_test hf (hA.cont k V)
  have i : Integrable u := c.integrable_of_hasCompactSupport (compact_prod hf.1.1).smul_right
  refine ⟨∫ x, u x, ?_, ?_⟩
  · rw [corr_unique hF (hW k V) hf.1, ← integral_inner i]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [u, inner_smul_right]
    by_cases hx : (∏ j, f j (x j)) = 0
    · simp [hx]
    rw [eq k V _ (euclid_memP (prod_later hf x hx)), mul_comm]
  · rw [corr_unique hG (hW _ _) (reflected_ordered hf), integral_reflected,
      ← norm_integral c i]
    refine integral_congr_ae (Eventually.of_forall fun ⟨x, y⟩ => ?_)
    simp only [euclid_reflected, product_reflected, u, inner_smul_left, inner_smul_right]
    by_cases hx : (∏ j, f j (x j)) = 0
    · simp [hx]
    by_cases hy : (∏ j, f j (y j)) = 0
    · simp [hy]
    rw [pointPairing T core κ hκ A hA W hW k k V V _
      (euclid_memP (prod_later hf x hx)) _ (euclid_memP (prod_later hf y hy))]
    unfold reflected
    ring

#print axioms PhysicalSector.prod_later
#print axioms PhysicalSector.continuous_test
#print axioms PhysicalSector.norm_integral
#print axioms PhysicalSector.vector
end PhysicalSector
