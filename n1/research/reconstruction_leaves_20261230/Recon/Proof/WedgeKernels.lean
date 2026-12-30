import Recon.Proof.WedgeKernelsBase
import Recon.Proof.WedgeKernelsGeo
import Recon.Proof.BoostFamily
import Recon.Proof.FamilyIntegral
import Recon.Proof.ProductFunction
import LatticeGap.Checks.Tube

/-! # The node `WedgeKernels`, from `ParamFamily`

The kernel is `R z = L (E (phase z))`, with `E l = β e^l` and `L` continuous and linear. So the average over `x` is `L` of
`β(p) ∫ h(x) e^{phase (bpt q x) p} dx`, which `ParamFamily` gives up to the edges, with all points `x` as variables of integration.
The phase depends on differences of the points only. -/

noncomputable section

open scoped ContDiff SchwartzMap Topology
open Complex hiding lift
open MeasureTheory Filter Set GoT LatticeGap Recon.Fixed Recon.BoostFam

attribute [-instance] SchwartzKernel.instMeasurableSpacePts

namespace Recon.WedgeK

variable {n : ℕ}

/-- The product of the supports. -/
def supp (h : Fin n → Test) : Set (Fin n → E4) := univ.pi fun j => tsupport (h j)

theorem supp_right {h : Fin (n + 1) → Test} (hw : Wedge h) {x : Fin (n + 1) → E4} (hx : x ∈ supp h) : Right x := fun j =>
  hw.2 j.castSucc j.succ j.castSucc_lt_succ _ (hx _ (mem_univ _)) _ (hx _ (mem_univ _))

theorem supp_compact {h : Fin n → Test} (hc : ∀ j, HasCompactSupport (h j)) : IsCompact (supp h) := isCompact_univ_pi hc

theorem tsupport_sub (h : Fin n → Test) : tsupport (fun x : Fin n → E4 => ∏ j, h j (x j)) ⊆ supp h :=
  closure_minimal (fun x hx => by by_contra hn; exact hx (prod_zero hn)) (isClosed_set_pi fun _ _ => isClosed_tsupport _)

/-- An integral over the supports of a function that is continuous there, and holomorphic in the parameter. -/
theorem holo {h : Fin n → Test} (hc : ∀ j, HasCompactSupport (h j)) {U : Set ℂ} (oU : IsOpen U) {g : ℂ → (Fin n → E4) → ℂ}
    (cg : ContinuousOn (fun p : (Fin n → E4) × ℂ => g p.2 p.1) (supp h ×ˢ U)) (dg : ∀ x ∈ supp h, DifferentiableOn ℂ (fun t => g t x) U) :
    DifferentiableOn ℂ (fun t => ∫ x, (∏ j, h j (x j)) * g t x) U := by
  intro s hs
  have cC : IsCompact (supp h) := supp_compact hc
  have mC : MeasurableSet (supp h) := cC.isClosed.measurableSet
  haveI : CompactSpace (supp h) := isCompact_iff_compactSpace.mp cC
  let μ : Measure (supp h) := Measure.comap Subtype.val volume
  haveI : IsFiniteMeasure μ := ⟨by
    rw [(MeasurableEmbedding.subtype_coe mC).comap_apply, Set.image_univ, Subtype.range_coe]; exact cC.measure_lt_top⟩
  have sub (g : (Fin n → E4) → ℂ) : ∫ x : supp h, g x * ∏ j, h j (x.1 j) ∂μ = ∫ x, (∏ j, h j (x j)) * g x := by
    rw [integral_subtype_comap mC fun x => g x * ∏ j, h j (x j),
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [prod_zero hx, mul_zero]]
    simp only [mul_comm]
  have := holo_int μ oU (fun (x : supp h) t => g t x.1) (cg.comp (f := fun p : supp h × ℂ => (p.1.1, p.2)) (by fun_prop) fun p hp => ⟨p.1.2, hp.2⟩)
    (fun x => dg x.1 x.2) (fun x => ∏ j, h j (x.1 j)) ((prod_cont h).comp continuous_subtype_val) (HasCompactSupport.of_compactSpace _) hs
  have e : (fun t => ∫ x, (∏ j, h j (x j)) * g t x) = fun t => ∫ x : supp h, g t x.1 * ∏ j, h j (x.1 j) ∂μ := funext fun t => (sub (g t)).symm
  rw [e]
  exact this.differentiableAt.differentiableWithinAt

/-- The integral of a family that is continuous near the supports. -/
theorem exists_average {m : ℕ} {h : Fin n → Test} (hc : ∀ j, HasCompactSupport (h j)) (G : (Fin n → E4) → 𝓢(Fin m → E4, ℂ))
    (cG : ∀ x ∈ supp h, ContinuousAt G x) :
    ∃ F : 𝓢(Fin m → E4, ℂ), (∀ p, F p = ∫ x, (∏ j, h j (x j)) * G x p) ∧
      ∀ w : 𝓢(Fin m → E4, ℂ) →L[ℂ] ℂ, ∫ x, (∏ j, h j (x j)) * w (G x) = w F := by
  have c : Continuous fun x => (∏ j, h j (x j)) • G x := continuous_of_tsupport fun x hx =>
    (prod_cont h).continuousAt.smul (cG x (tsupport_sub h (tsupport_smul_subset_left _ _ hx)))
  obtain ⟨F, hF, hw⟩ := Family.exists_integral (μ := (volume : Measure (Fin n → E4))) _ c fun k l =>
    (((schwartz_withSeminorms ℂ (Fin m → E4) ℂ).continuous_seminorm (k, l)).comp c).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (supp_compact hc) fun x hx => by simp [prod_zero hx])
  refine ⟨F, fun y => by rw [hF]; rfl, fun w => ?_⟩
  rw [← hw]
  exact integral_congr_ae (Eventually.of_forall fun b => by simp only [map_smul, smul_eq_mul])

/-- Near each parameter the exponent is bounded on the supports and the support of the cutoff. -/
theorem locally_bounded {h : Fin (n + 1) → Test} (hw : Wedge h) {β : E4 → ℂ} {C : ℝ} (βC : ∀ p, β p ≠ 0 → √(spaceSq p) ≤ p 0 + C) (q₀ : ℂ × ℝ) :
    ∃ M : ℝ, ∀ᶠ q in 𝓝[cl ×ˢ Icc 0 1] q₀, ∀ x ∈ supp h, ∀ p, cut β n p ≠ 0 → (mL q.1 x p + cL q.2 p).re ≤ M := by
  let Y : (ℂ × ℝ) × (Fin (n + 1) → E4) → ℝ := fun r => ∑ j : Fin n, |C| * im r.1 r.2 j 0
  have cY : Continuous Y := continuous_finset_sum _ fun j _ => continuous_const.mul (im_cont j 0)
  have cC : IsCompact (supp h) := supp_compact hw.1
  obtain ⟨M, hM⟩ := (cC.image (cY.comp (continuous_const.prodMk continuous_id) : Continuous fun x => Y (q₀, x))).bddAbove
  refine ⟨M + 1, ?_⟩
  have near : ∀ᶠ q in 𝓝 q₀, ∀ x ∈ supp h, Y (q, x) < M + 1 :=
    cC.eventually_forall_of_forall_eventually fun x hx => cY.continuousAt.eventually_lt continuousAt_const
      ((hM (mem_image_of_mem _ hx)).trans_lt (lt_add_one M))
  filter_upwards [nhdsWithin_le_nhds near, self_mem_nhdsWithin] with q hq hS x hx p hp
  have := re_le hS.1 hS.2.1 (supp_right hw hx) p fun j => βC _ (Finset.prod_ne_zero_iff.mp hp j (Finset.mem_univ j))
  rw [← ContinuousLinearMap.add_apply, ← phase_bpt]
  exact this.trans (hq x hx).le

end Recon.WedgeK

namespace Recon.Fixed
open WedgeK

/-- **The node `WedgeKernels`.** -/
theorem wedgeKernels_of (hP : ParamFamily) : WedgeKernels := by
  obtain ⟨β, C, β1, βt, βC, κ, hκ, ρ, ρ1, data⟩ := exists_data
  refine ⟨β, β1, κ, hκ, ρ, ρ1, fun n => ?_⟩
  obtain ⟨E, L, dec, e, cE, dE, hR⟩ := data n
  have cR : ContinuousOn (fun z => E (phaseL z)) (tube (n + 1)) := cE.comp (phase_diff n).continuous.continuousOn dec
  have dR (w : 𝓢(Fin (n + 1) → E4, ℂ) →L[ℂ] ℂ) : DifferentiableOn ℂ (fun z => w (L (E (phaseL z)))) (tube (n + 1)) :=
    (dE (w.comp L)).comp (phase_diff n).differentiableOn dec
  refine ⟨fun z => L (E (phaseL z)), L.continuous.comp_continuousOn cR, dR, hR, fun h hw => ?_⟩
  obtain ⟨P, hh⟩ := productFunction (n + 1) h
  have hh' : (P : (Fin (n + 1) → E4) → ℂ) = fun x => ∏ j, h j (x j) := funext hh
  have sP : tsupport P ⊆ supp h := by rw [hh']; exact tsupport_sub h
  haveI : (volume : Measure (Fin (n + 1) → E4)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  obtain ⟨K, cK, hK⟩ := hP (Fin n → E4) (Fin (n + 1) → E4) volume (ℂ × ℝ) (cl ×ˢ Icc 0 1) (cut β n) P (fun q => mL q.1) (fun q => cL q.2)
    (βt n) (P.smooth ⊤) ((supp_compact hw.1).of_isClosed_subset (isClosed_tsupport _) sP) mL_cont.continuousOn cL_cont.continuousOn
    (fun q _ p hp => mL_inj q.1 p hp) fun q _ => by
      obtain ⟨M, hM⟩ := locally_bounded hw βC q
      exact ⟨M, hM.mono fun q hq x hx => hq x (sP hx)⟩
  have avg (t) (ht : t ∈ cl) (ε : ℝ) (hε : ε ∈ Icc (0 : ℝ) 1) (hh2 : t ∈ op ∨ 0 < ε) (w : 𝓢(Fin (n + 1) → E4, ℂ) →L[ℂ] ℂ) :
      w (L (K (t, ε))) = ∫ x : Fin (n + 1) → E4, (∏ j, h j (x j)) * w (L (E (phaseL (bpt (t, ε) x)))) := by
    have mem {x} (hx : x ∈ supp h) : bpt (t, ε) x ∈ tube (n + 1) := bpt_mem ht hε.1 hh2 (supp_right hw hx)
    obtain ⟨F, hF, hFw⟩ := exists_average hw.1 (fun x => E (phaseL (bpt (t, ε) x))) fun x hx =>
      ContinuousAt.comp (f := bpt (t, ε)) (g := fun z => E (phaseL z)) (cR.continuousAt (tube_open.mem_nhds (mem hx)))
        (bpt_cont.comp (continuous_const.prodMk continuous_id)).continuousAt
    refine Eq.trans ?_ (hFw (w.comp L)).symm
    change _ = w (L F)
    congr 2; ext p
    rw [hK _ ⟨ht, hε⟩, hF, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hh]
    by_cases hx : x ∈ supp h
    · rw [e _ (dec _ (mem hx)), phase_bpt, ContinuousLinearMap.add_apply]; ring
    · rw [prod_zero hx]; ring
  refine ⟨fun q => L (K q), L.continuous.comp_continuousOn cK, fun w => ?_, avg⟩
  have oop : IsOpen op := (isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const)
  have sub {t} (ht : t ∈ op) : t ∈ cl := ⟨ht.1.le, ht.2.le⟩
  have mem {t} (ht : t ∈ op) {x} (hx : x ∈ supp h) : bpt (t, 0) x ∈ tube (n + 1) := bpt_mem (sub ht) le_rfl (Or.inl ht) (supp_right hw hx)
  refine (holo hw.1 oop (g := fun t x => w (L (E (phaseL (bpt (t, 0) x))))) ?_ fun x hx => ?_).congr fun t ht =>
    avg t (sub ht) 0 ⟨le_rfl, zero_le_one⟩ (Or.inl ht) w
  · exact (dR w).continuousOn.comp (f := fun p : (Fin (n + 1) → E4) × ℂ => bpt (p.2, 0) p.1)
      (bpt_cont.comp (f := fun p : (Fin (n + 1) → E4) × ℂ => ((p.2, (0 : ℝ)), p.1)) (by fun_prop)).continuousOn fun p hp => mem hp.2 hp.1
  · exact (dR w).comp (bpt_diff x).differentiableOn fun t ht => mem ht hx

example : ParamFamily → WedgeKernels := wedgeKernels_of

end Recon.Fixed
