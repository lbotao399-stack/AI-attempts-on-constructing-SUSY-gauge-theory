import TargetReconstruction.VacuumSectors.Nodes
import Recon.Proof.InsertionTools
import TargetReconstruction.VacuumSectors.SmearingBounds
import TargetReconstruction.VacuumSectors.SmearingKernel
import TargetReconstruction.VacuumSectors.SmearingValue

namespace TargetReconstruction.Donor
open MeasureTheory Filter GoT LatticeGap LatticeDag.Sectors SchwartzKernel
open scoped Topology SchwartzMap InnerProductSpace
noncomputable section

namespace Smearing

variable {T : GoT.Theory} {C : Central T} {F : C.Λ → Sector T} {good : Set C.Λ}

/-- Evaluating the common kernel gives the desired sector maps, extended by zero off the good set. -/
theorem sectorMaps (hp : ∀ a ∈ good, OnePure (F a).theory) (hb : ∀ v k, FieldEstimate F good v k)
    (k : ℕ) (v : Fin k → T.L) :
    ∃ Φ : ∀ a, 𝓢(Fin k → E4, ℂ) →L[ℂ] (F a).H,
      (∀ a ∈ good, IsSmearing (F a).theory v (Φ a)) ∧
      ∃ (c : ℝ) (m : ℕ), ∀ a ∈ good, ∀ P, ‖Φ a P‖ ≤ c * sn m P := by
  classical
  obtain ⟨c, m, c0, b⟩ := wordEstimate hp hb v 0
  let W := fun a : good => Recon.Ins.word (T := (F a).theory) v
  have hW (a : good) (f : Fin k → Test) : ‖W a f‖ ≤ c * ∏ j, sn m (f j) := by
    have e := b a a.2 f
    rw [Point.energy_zero] at e
    rw [show W a f = _ from Recon.Ins.word_apply (T := (F a).theory) v f]
    exact e
  obtain ⟨A, hA, d, n, h⟩ := familyKernel (H := fun a : good => (F a).H) W c c0 m hW
  refine ⟨fun a => if ha : a ∈ good then A ⟨a, ha⟩ else 0, ?_, d, n, ?_⟩
  · intro a ha f P hP
    simp only [dif_pos ha]
    exact (hA ⟨a, ha⟩ f P hP).trans (Recon.Ins.word_apply (T := (F a).theory) v f)
  · intro a ha P
    simp only [dif_pos ha]
    exact h ⟨a, ha⟩ P

/-- The fibre identity for words extends to every test of all points. -/
theorem sectorValue (laws : FibreLaws C F) (hg : ∀ᵐ a ∂C.μ, a ∈ good)
    (hp : ∀ a ∈ good, OnePure (F a).theory) {k : ℕ} (v : Fin k → T.L)
    (Φ : ∀ a, 𝓢(Fin k → E4, ℂ) →L[ℂ] (F a).H) (hΦ : ∀ a ∈ good, IsSmearing (F a).theory v (Φ a))
    (hb : ∃ (c : ℝ) (m : ℕ), ∀ a ∈ good, ∀ P, ‖Φ a P‖ ≤ c * sn m P)
    (Φ' : 𝓢(Fin k → E4, ℂ) →L[ℂ] T.H) (hΦ' : IsSmearing T v Φ') (P : 𝓢(Fin k → E4, ℂ)) :
    Average C.μ (fun a => (innerSL ℂ ((F a).Ω : (F a).H)).comp (Φ a))
      (fun E => (innerSL ℂ (T.Ω : T.H)).comp ((C.R E).comp Φ')) P := by
  haveI := C.prob
  obtain ⟨c, m, b⟩ := hb
  refine averageProducts (c := c) (m := m) ?_ ?_ P
  · filter_upwards [hg] with a ha
    intro Q
    have vac : ‖((F a).Ω : (F a).H)‖ = 1 := (hp a ha).fields.vacuum_norm
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    exact (norm_inner_le_norm _ _).trans (by rw [vac, one_mul]; exact b a ha Q)
  · intro f hf Q hQ
    let l := List.ofFn fun j => (v j, f j)
    have hl : ∀ p ∈ l, HasCompactSupport p.2 := by
      intro p h
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
      exact hf i
    obtain ⟨hi, he⟩ := laws.value l hl
    have eq : (fun a => ⟪((F a).Ω : (F a).H), Φ a Q⟫_ℂ) =ᵐ[C.μ] fun a => vev (F a).theory l := by
      filter_upwards [hg] with a ha
      simp only [hΦ a ha f Q hQ, vev, l, List.map_ofFn]
      rfl
    refine ⟨hi.congr eq.symm, fun E hE => (integral_congr_ae (ae_restrict_of_ae eq)).trans ((he E hE).trans ?_)⟩
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, hΦ' f Q hQ, word, l, List.map_ofFn]
    rfl

end Smearing

/-- Outside one null set all words admit uniformly bounded smearings with the prescribed averages. -/
theorem uniformSmearing : UniformSmearing := by
  intro T hL _ _ C F laws pure
  obtain ⟨good, meas, null, hp, hb⟩ := Smearing.goodSet hL laws pure
  have hg : ∀ᵐ a ∂C.μ, a ∈ good := ae_iff.mpr null
  choose Φ hΦ b using Smearing.sectorMaps (C := C) hp hb
  refine ⟨good, fun a k v => Φ k v a, meas, null, hp, fun a ha k v => hΦ k v a ha, ?_, ?_⟩
  · intro k v
    obtain ⟨c, m, h⟩ := b k v
    exact ⟨c, Finset.Iic (m, m), h⟩
  · intro k v Φ' hΦ' P
    exact Smearing.sectorValue laws hg hp v (Φ k v) (hΦ k v) (b k v) Φ' hΦ' P

end
end TargetReconstruction.Donor
