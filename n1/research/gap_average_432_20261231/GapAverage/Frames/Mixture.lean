import GapAverage.Frames.Basic

/-!
# The vacuum sectors with the labels of the average

One linear right inverse of the label map chooses representatives for all sectors.
It also gives a single word to which we can apply `Decomposes.part`.
-/

noncomputable section
open MeasureTheory Filter GoT LatticeGap
open Paper (Field)
open TargetReconstruction (Ops Wightman Regular)
open GapFromTarget GapFromTarget.Dictionary
open scoped InnerProductSpace

namespace GapAverage.Frames

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {j : (Field → ℂ) →ₗ[ℂ] V}
  {d : Fin 4 → V →ₗ[ℂ] V} {δ δstar : Fin 2 → V →ₗ[ℂ] V} {N : Names V}
  {T F : TargetReconstruction.Theory V} {K : GoT.Theory}

/-- The field is linear in both arguments, before choosing representatives. -/
private def mixtureField (hF : Wightman o F) : V →ₗ[ℂ] TargetReconstruction.Test →ₗ[ℂ] Module.End ℂ F.domain :=
  LinearMap.mk₂ ℂ F.field
    (fun v w f => LinearMap.ext fun ψ => by simpa using hF.linear_label 1 v w f ψ)
    (fun c v f => LinearMap.ext fun ψ => by
      have hz : F.field 0 f ψ = 0 := by simpa using hF.linear_label 1 0 0 f ψ
      simpa [hz] using hF.linear_label c v 0 f ψ)
    (fun v f g => LinearMap.ext fun ψ => by simpa using hF.linear v 1 f g ψ)
    (fun c v f => LinearMap.ext fun ψ => by
      have hz : F.field v 0 ψ = 0 := by simpa using hF.linear v 1 0 0 ψ
      simpa [hz] using hF.linear v c f 0 ψ)

/-- The chosen representatives define a sector even on the exceptional set. -/
private def mixtureSector (K : GoT.Theory) (σ : K.L →ₗ[ℂ] V) (hF : Wightman o F) (hr : Regular F) : LatticeGap.Sector K where
  H := F.H
  U := rep hF
  Ω := dom hF hr ⟨F.vacuum, hF.vacuum_mem⟩
  field := (((mixtureField hF).comp σ).compl₂ pull.toLinearMap).compr₂ (dom hF hr).conj.toLinearMap
  Q := 0
  Qb := 0

/-- Where the zero fields agree, the label map of the average gives a frame. -/
private def mixtureFrame (fr : Frame o j d δ δstar N T K) (σ : K.L →ₗ[ℂ] V) (hσ : ∀ a, fr.q (σ a) = a)
    (hF : Wightman o F) (hr : Regular F) (same : ∀ v, Zero F v ↔ Zero T v) :
    Frame o j d δ δstar N F (mixtureSector K σ hF hr).theory where
  i := LinearIsometryEquiv.refl ℂ F.H
  q := fr.q
  surjective := fr.surjective
  kernel v := (fr.kernel v).trans (same v).symm
  vacuum := rfl
  trans _ _ := rfl
  lor _ _ := rfl
  field v f h hf ψ χ hχ := by
    have hp : pull h = f := by
      ext x
      obtain ⟨y, rfl⟩ := pt.surjective x
      exact (pull_apply h y).trans (hf y)
    have hz : Zero F (σ (fr.q v) - v) :=
      (same _).2 ((fr.kernel _).1 (by rw [map_sub, hσ, sub_self]))
    have he : mixtureField hF (σ (fr.q v) - v) f = 0 := hz f
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at he
    have hc : χ = dom hF hr ψ := Subtype.ext hχ
    subst χ
    change ((dom hF hr).conj (mixtureField hF (σ (fr.q v)) (pull h)) (dom hF hr ψ) : F.H) = _
    rw [hp, he, LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    rfl
  dim := fr.dim
  star := fr.star
  rot := fr.rot
  der := fr.der
  variation := fr.variation
  variation_star := fr.variation_star
  a := fr.a
  r := fr.r
  φ := fr.φ
  φb := fr.φb
  R := fr.R
  J := fr.J
  Jb := fr.Jb
  Θ := fr.Θ

/-- The expectation of a list is the vacuum value of the word in the chosen representatives. -/
private theorem mixtureVev (fr : Frame o j d δ δstar N F K) (hF : Wightman o F) (hr : Regular F)
    (σ : K.L →ₗ[ℂ] V) (hσ : ∀ a, fr.q (σ a) = a) (l : List (K.L × Test)) :
    vev K l = ⟪F.vacuum, F.word (l.map fun p => (σ p.1, pull p.2)) ⟨F.vacuum, hF.vacuum_mem⟩⟫_ℂ := by
  let Ω : F.domain := ⟨F.vacuum, hF.vacuum_mem⟩
  have word : (l.map fun p => K.field p.1 p.2).prod K.Ω =
      e fr hF hr (F.word (l.map fun p => (σ p.1, pull p.2)) Ω) := by
    induction l with
    | nil => exact vacuum_e fr hF hr
    | cons p l ih =>
      rw [List.map_cons, List.prod_cons, Module.End.mul_apply, ih]
      have step := field_e fr hF hr (σ p.1) p.2 (F.word (l.map fun q => (σ q.1, pull q.2)) Ω)
      rw [hσ] at step
      exact step
  unfold vev
  rw [word, vacuum_e fr hF hr]
  exact inner_e fr hF hr Ω _

/-- The sectors have the labels of the average and their vacuum values average to those of the given frame. -/
theorem mixtureNode : MixtureNode := by
  intro V _ _ o j d δ δstar N T hT rT K hfr S _ P F dec same
  obtain ⟨fr⟩ := hfr
  obtain ⟨σ, hσ⟩ := fr.q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr fr.surjective)
  have hr : ∀ a, fr.q (σ a) = a := fun a => LinearMap.congr_fun hσ a
  let E := fun s => mixtureSector K σ (dec.wightman s) (dec.regular s)
  refine ⟨E, ?_, ?_⟩
  · intro l _
    let w := l.map fun p => (σ p.1, pull p.2)
    obtain ⟨Ω, _, hΩ, part⟩ := dec.part Set.univ MeasurableSet.univ
    obtain ⟨hi, hav⟩ := part w
    rw [setIntegral_univ, hΩ rfl] at hav
    have he : (fun s => vev (E s).theory l) =ᵐ[P]
        fun s => ⟪(F s).vacuum, (F s).word w ⟨(F s).vacuum, (dec.wightman s).vacuum_mem⟩⟫_ℂ := by
      filter_upwards [same] with s hs
      exact mixtureVev (mixtureFrame fr σ hr (dec.wightman s) (dec.regular s) hs) (dec.wightman s) (dec.regular s) σ hr l
    exact ⟨hi.congr he.symm, (integral_congr_ae he).trans (hav.trans (mixtureVev fr hT rT σ hr l).symm)⟩
  · filter_upwards [same] with s hs
    exact ⟨mixtureFrame fr σ hr (dec.wightman s) (dec.regular s) hs⟩

end GapAverage.Frames
