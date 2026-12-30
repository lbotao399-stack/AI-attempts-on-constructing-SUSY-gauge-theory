import Recon.Proof.Tower
import Recon.Proof.Tools

/-! # The node `PointVectors`

`A k V z = Φ k V (R k z)`, with `Φ` from `Tower` and `R` from `PointKernels`. In `PointField.step` both sides are one functional of two integrals of
families of Schwartz functions, and the two integrals agree by a translation of the variable. -/

noncomputable section

open scoped ContDiff SchwartzMap InnerProductSpace Topology
open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors LatticeDag.FieldNodes

-- This instance on `Pts E k` also applies to `E4`, beside the usual one.
attribute [-instance] SchwartzKernel.instMeasurableSpacePts

namespace Recon

namespace PointAux

/-- The values of a smearing are limits of local vectors. -/
theorem smearing_local {T : Theory} {k : ℕ} {V : Fin k → T.L} {Φ : 𝓢(Fin k → E4, ℂ) →L[ℂ] T.H} (hΦ : IsSmearing T V Φ)
    (P : 𝓢(Fin k → E4, ℂ)) : Φ P ∈ closure (T.U.smooth.subtype '' (T.localVectors : Set T.U.smooth)) := by
  refine map_mem_closure Φ.continuous (SchwartzKernel.products_dense E4 k P) fun Q hQ => ?_
  rw [← Submodule.map_coe]
  induction hQ using Submodule.span_induction with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
  | mem Q h =>
    obtain ⟨f, cf, hQ⟩ := h
    rw [hΦ f Q hQ]
    refine Submodule.mem_map_of_mem (f := T.U.smooth.subtype) (Submodule.subset_span ⟨List.ofFn fun j => (V j, f j), ?_, ?_⟩)
    · intro p hp
      obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).mp hp
      exact cf j
    · rw [List.map_ofFn]; rfl

/-- The average of a function over common translations with a test function, tested with a functional. -/
theorem exists_common {m : ℕ} (s : Test) (Q : 𝓢(Fin m → E4, ℂ)) : ∃ F : 𝓢(Fin m → E4, ℂ), (∀ y, F y = ∫ b, s b * Q (y - fun _ => b)) ∧
    ∀ w : 𝓢(Fin m → E4, ℂ) →L[ℂ] ℂ, ∫ b, s b * w (tr (fun _ => b) Q) = w F := by
  have c : Continuous fun b : E4 => s b • tr (fun _ : Fin m => b) Q :=
    s.continuous.smul ((Shift.continuous_tr Q).comp (continuous_pi fun _ => continuous_id))
  obtain ⟨F, hF, hw⟩ := Family.exists_integral (μ := (volume : Measure E4)) _ c fun k n => by
    obtain ⟨D, D0, hD⟩ := Shift.semi_tr k n Q
    have i : Integrable fun x : E4 => D * (2 ^ k * (‖s x‖ + ‖x‖ ^ k * ‖s x‖)) :=
      ((s.integrable.norm.add (s.integrable_pow_mul volume k)).const_mul _).const_mul _
    refine i.mono' (((schwartz_withSeminorms ℂ (Fin m → E4) ℂ).continuous_seminorm (k, n)).comp c).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (apply_nonneg _ _), map_smul_eq_mul]
    have p : (1 + ‖x‖) ^ k ≤ 2 ^ k * (1 + ‖x‖ ^ k) := by
      refine (add_pow_le zero_le_one (norm_nonneg x) k).trans ?_
      rw [one_pow]
      gcongr
      · norm_num
      · exact Nat.sub_le _ _
    calc _ ≤ ‖s x‖ * (D * (2 ^ k * (1 + ‖x‖ ^ k))) := by
          gcongr
          refine (hD _).trans (mul_le_mul_of_nonneg_left (le_trans ?_ p) D0)
          gcongr
          exact pi_norm_const_le x
      _ = _ := by ring
  refine ⟨F, fun y => by rw [hF]; rfl, fun w => ?_⟩
  rw [← hw]
  exact integral_congr_ae (Eventually.of_forall fun b => by simp only [map_smul, smul_eq_mul])

/-- The integral of a continuous family against a function with compact support. -/
theorem exists_compact {m : ℕ} (h : Test) (ch : HasCompactSupport h) (G : E4 → 𝓢(Fin m → E4, ℂ)) (cG : Continuous G) :
    ∃ F : 𝓢(Fin m → E4, ℂ), (∀ y, F y = ∫ x, h x * G x y) ∧ ∀ w : 𝓢(Fin m → E4, ℂ) →L[ℂ] ℂ, ∫ x, h x * w (G x) = w F := by
  have c : Continuous fun x => h x • G x := h.continuous.smul cG
  obtain ⟨F, hF, hw⟩ := Family.exists_integral (μ := (volume : Measure E4)) _ c fun k n =>
    (((schwartz_withSeminorms ℂ (Fin m → E4) ℂ).continuous_seminorm (k, n)).comp c).integrable_of_hasCompactSupport
      (HasCompactSupport.intro ch fun x hx => by simp [image_eq_zero_of_nmem_tsupport hx])
  refine ⟨F, fun y => by rw [hF]; rfl, fun w => ?_⟩
  rw [← hw]
  exact integral_congr_ae (Eventually.of_forall fun b => by simp only [map_smul, smul_eq_mul])

theorem continuous_step {k : ℕ} (σ : ℝ) (z : Fin k → Fin 4 → ℂ) :
    Continuous fun x : E4 => (Fin.cons (up σ x) (upAll σ z) : Fin (k + 1) → Fin 4 → ℂ) := by
  refine continuous_pi fun j => Fin.cases ?_ (fun j => ?_) j
  · simp only [Fin.cons_zero]; unfold up; fun_prop
  · simp only [Fin.cons_succ]; exact continuous_const

end PointAux

open PointAux

/-- **The node `PointVectors`.** -/
theorem pointVectors (h1 : Tower) (h2 : PointKernels) : PointVectors := by
  intro T hT κ hκ
  obtain ⟨Φ, hΦ, htr, m, hfront⟩ := h1 T hT.laws hT.vacuum_trans
  obtain ⟨κ', hκ', R, R0, Rc, Rt, Rs⟩ := h2
  refine ⟨fun k V z => ⟨Φ k V (R k z), m k V _⟩, ⟨fun V z => Subtype.ext ?_, fun k V => ?_, fun k V u => ?_, fun k V a z hz => ?_, ?_⟩,
    fun k V z _ => smearing_local (hΦ k V) _⟩
  · change Φ 0 V (R 0 z) = _
    rw [hΦ 0 V (fun j => j.elim0) _ fun x => by simp [R0]]
    simp
  · exact (Φ k V).continuous.comp_continuousOn (Rc k).1
  · exact (Rc k).2 ((innerSL ℂ u).comp (Φ k V))
  · change T.U.trans a (Φ k V (R k z)) = Φ k V (R k _)
    rw [Rt k a z hz, htr]
  intro k V h ch σ hσ z hz u
  let w : 𝓢(Fin (k + 1) → E4, ℂ) →L[ℂ] ℂ := (innerSL ℂ u).comp (Φ (k + 1) V)
  obtain ⟨B, hB⟩ := exists_front k h
  obtain ⟨F, hF, hFw⟩ := exists_compact h ch (fun x => R (k + 1) (Fin.cons (up σ x) (upAll σ z)))
    ((Rc (k + 1)).1.comp_continuous (continuous_step σ z) fun x => step_mem hz x hσ)
  obtain ⟨F', hF', hFw'⟩ := exists_common (κ' σ) (B (R k z))
  have e : F = F' := by
    ext y
    rw [hF, hF', ← integral_sub_left_eq_self _ volume (y 0)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Rs k σ hσ z hz, hB, Pi.sub_apply, sub_sub_cancel]
    ring
  have f0 := hfront k V h (R k z) (B (R k z)) (hB _)
  change ∫ x, h x * w (R (k + 1) (Fin.cons (up σ x) (upAll σ z))) = _
  rw [hFw, e, ← hFw', heatUnique T.U hT.spectrum hκ hκ' σ hσ, ← f0, Band.smear_apply]
  have i := integral_inner (𝕜 := ℂ) (T.U.smear_integrable (κ' σ) (Φ (k + 1) V (B (R k z)))) u
  simp only [inner_smul_right] at i
  rw [← i]
  refine integral_congr_ae (Eventually.of_forall fun b => ?_)
  change _ * ⟪u, Φ (k + 1) V (tr (fun _ => b) (B (R k z)))⟫_ℂ = _
  rw [htr]

example (h1 : Tower) (h2 : PointKernels) : PointVectors := pointVectors h1 h2

end Recon
