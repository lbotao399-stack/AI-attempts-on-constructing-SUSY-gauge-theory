import WardDag.ModelExists
import WardDag.LorentzModel
import WardDag.FieldsModel
import WardDag.SectorModel
import WardDag.MultipletModel
import D4Bridge.MirrorTest

noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology MeasureTheory
namespace GoT
open Ward

/-- Real and imaginary part of a test. -/
def ModelExists.reT (f : Test) : RealTest := ⟨(1 / 2 : ℂ) • (f + XuGap.NativeSchwartz.conjugated f), fun x => by
  simp [XuGap.NativeSchwartz.conjugated_apply, add_comm, Complex.conj_ofNat]⟩
def ModelExists.imT (f : Test) : RealTest := ⟨(-I / 2 : ℂ) • (f - XuGap.NativeSchwartz.conjugated f), fun x => by
  simp [XuGap.NativeSchwartz.conjugated_apply, Complex.conj_ofNat]; ring⟩
theorem ModelExists.reim (f : Test) : f = (ModelExists.reT f).1 + I • (ModelExists.imT f).1 := by
  ext x
  simp only [ModelExists.reT, ModelExists.imT, SchwartzMap.add_apply, SchwartzMap.smul_apply, SchwartzMap.sub_apply, smul_eq_mul]
  linear_combination ((f x) / 2 - (XuGap.NativeSchwartz.conjugated f x) / 2) * I_sq

/-- The glue: the pieces give T3. -/
theorem WardProof.ModelExists (h1 : Ward.LorentzModel) (h2 : Ward.FieldsModel) (h3 : Ward.SectorModel)
    (h4 : Ward.MultipletModel) : Ward.ModelExists := by
  intro T h b
  obtain ⟨A, hA⟩ := h1 T h b
  obtain ⟨Φ, hΦ⟩ := h2 T h b
  obtain ⟨F, hs, hc, ⟨c, c0, hJ⟩, hB⟩ := h4 T h b Φ hΦ
  obtain ⟨Z, rfl, rfl⟩ := h3 T h b A Φ hA hΦ
  refine ⟨{ toBase := b, Z := Z, lor := hA.lor, position := hA.position, vacuum := hΦ.vacuum, grade := hΦ.grade
            parity := hΦ.parity, Q := hΦ.Q, bar := hΦ.bar, F := F, smear := hs
            C := { test := fun f => (ModelExists.reT f, ModelExists.imT f), label := Prod.mk, sample := ?_ }
            label := fun _ _ => rfl, test := ?_, scalar := hc, c := c, c_ne := c0, current := hJ, top := hB }, rfl⟩
  · intro f hf p v
    obtain ⟨⟨V, z⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    refine LinearMap.ext fun v => Subtype.ext ?_
    have e : (v : T.H) = ((⟨v, b.smooth ▸ v.2⟩ : T.U.smooth) : T.H) := rfl
    have a := hs (ModelExists.reT f) p V z v _ e
    have a' := hs (ModelExists.imT f) p V z v _ e
    have a'' := hΦ.smear f hf p V z v _ e
    change (F.smear (ModelExists.reT f) p (lab T V z) v : T.H) + I • (F.smear (ModelExists.imT f) p (lab T V z) v : T.H) =
      ((Z.fields.smear (p, lab T V z) f).act v : T.H)
    rw [a, a', a'']
    conv_rhs => rw [ModelExists.reim f]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
    rfl
  · intro f x
    have := congrArg (fun g : Test => g x) (ModelExists.reim f)
    simpa using this

end GoT
