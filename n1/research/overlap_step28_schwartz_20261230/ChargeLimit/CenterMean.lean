import ChargeLimit.ScaledLine

/-! Compute the centered overlap from two raw observables of the
mixture. This uses invariance in each component, not a factorization
of any finite-scale measurements. -/
noncomputable section
open Paper MeasureTheory Filter
open scoped InnerProductSpace ComplexConjugate
namespace ChargeLimit.GNS
open Physical

def subtract (u : Formal) (c : ℂ) := u - c • ket []

lemma InvariantState.subtract_overlap {m : Word → ℂ} (h : InvariantState m)
    (u : Formal) (c : ℂ) (a : X) :
    overlap m (subtract u c) 0 a =
      overlap m u 0 a - 2 * (conj c * coefficient m u).re + ‖c‖^2 := by
  obtain ⟨R⟩ := h.positive.space
  have hf : motion a 1 (ket []) = ket [] := by rw [motion_ket,basisMotion]
  have he : gram (entry m) (ket []) (motion a 1 u) = coefficient m u := by
    have he' := R.preserves h.invariant a 1 (ket []) u
    rw [hf] at he'
    exact he'
  have hb : (⟪R.embed u,c • R.embed (ket [])⟫_ℂ).re =
      (⟪c • R.embed (ket []),R.embed u⟫_ℂ).re :=
    inner_re_symm (𝕜:=ℂ) (R.embed u) (c • R.embed (ket []))
  have hx : (⟪c • R.embed (ket []),c • R.embed (ket [])⟫_ℂ).re = ‖c • R.embed (ket [])‖^2 :=
    inner_self_eq_norm_sq (𝕜:=ℂ) _
  rw [overlap,overlap,motion_one,motion_one,← R.pairing,subtract,map_sub,map_sub,
    map_smul,map_smul,hf,map_sub,map_smul,inner_sub_left,inner_sub_right,inner_sub_right,
    Complex.sub_re,Complex.sub_re,Complex.sub_re,hb,inner_smul_left,inner_smul_left,hx]
  simp only [R.pairing,he,coefficient,norm_smul,
    show ‖R.embed (ket [])‖ = 1 from R.vacuum_unit h.unit,mul_one]
  ring

variable {S : Type*} [MeasurableSpace S] {P : Measure S} {M : S → Word → ℂ}
  {m : Word → ℂ} {u : Formal}

lemma short_vacuum : ket [] ∈ compactSums ⊓ short 2 :=
  ⟨compact_ket (by simp [CompactWord]),short_ket (by simp)⟩

lemma short_subtract (hu : u ∈ compactSums ⊓ short 2) (c : ℂ) :
    subtract u c ∈ compactSums ⊓ short 2 :=
  Submodule.sub_mem _ hu (Submodule.smul_mem _ _ short_vacuum)

lemma MeanAt.overlap_mean (h : MeanAt P M m 4) (hu : u ∈ compactSums ⊓ short 2) (a : X) :
    Integrable (fun s => overlap (M s) u 0 a) P ∧
      (∫ s, overlap (M s) u 0 a ∂P) = overlap m u 0 a := by
  have hh := h.form (u:=motion 0 1 u) (v:=motion a 1 u)
    ⟨compact_motion _ _ hu.1,short_shift _ hu.2⟩
    ⟨compact_motion _ _ hu.1,short_shift _ hu.2⟩ (k:=2) (l:=2) le_rfl
  exact ⟨hh.integrable.re,(integral_re hh.integrable).trans (congrArg Complex.re hh.mean)⟩

lemma MeanAt.subtract_overlap [IsProbabilityMeasure P] (h : MeanAt P M m 4)
    (hs : ∀ᵐ s ∂P, InvariantState (M s)) (hu : u ∈ compactSums ⊓ short 2) (c : ℂ) (a : X) :
    overlap m (subtract u c) 0 a =
      overlap m u 0 a - 2 * (conj c * coefficient m u).re + ‖c‖^2 := by
  obtain ⟨hi,he⟩ := h.overlap_mean hu a
  have hz : MeanValue P (fun s => conj c * coefficient (M s) u) (conj c * coefficient m u) :=
    (h.form short_vacuum hu le_rfl).scale _
  have hz' : Integrable (fun s => 2 * (conj c * coefficient (M s) u).re) P :=
    hz.integrable.re.const_mul 2
  have hg : Integrable (fun s => overlap (M s) u 0 a - 2 * (conj c * coefficient (M s) u).re) P :=
    hi.sub hz'
  rw [← (h.overlap_mean (short_subtract hu c) a).2,
    integral_congr_ae (hs.mono (fun _ g => g.subtract_overlap u c a)),
    integral_add hg (integrable_const _),
    integral_sub hi hz',integral_const_mul,he,integral_const,
    probReal_univ,one_smul]
  have hr : (∫ s, (conj c * coefficient (M s) u).re ∂P) = (conj c * coefficient m u).re :=
    (integral_re hz.integrable).trans (congrArg Complex.re hz.mean)
  rw [hr]

end ChargeLimit.GNS
