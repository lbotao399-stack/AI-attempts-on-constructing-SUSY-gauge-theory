import SectorGap.Poincare
import XuGap.ActualShapePushforward
import XuGap.ActualContinuumSmearShift
import XuGap.LocalTransport
import WardLib.ModelLorentz
import WardLib.ModelPinned

/-!
# Literal test transport

The register uses the Haar-normalized push along a linear equivalence.
Pair against compact Schwartz tests to identify it with the Lorentz
pullback used for the original fields. This uses the determinant-one
law and checks the direction of the inverse.
-/

noncomputable section
open GoT GoT.Ward GoT.Lorentz GoT.WardLib.ModelLorentz XuGap MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace SectorGap.Register

variable {T : Theory} (M : Model T) (Fr : Frame M)

theorem pushed (g : SL2) (f : Test) :
    actualShapePush (M.Z.action.position g) f = pb g f := by
  let L := M.Z.action.position g
  have e : (⇑(actualShapePush L f) : E4 → ℂ) = ⇑(pb g f) := by
    apply WardLib.ModelPinned.read_unique (actualShapePush L f).continuous (pb g f).continuous
    intro k _
    calc
      _ = ∫ x, actualShapePush L f x • k x := by simp only [smul_eq_mul,mul_comm]
      _ = ∫ x, f x • k (L x) := actualShapePush_integral L f k
      _ = ∫ x, k x * pb g f x := by
        rw [← integral_lorentz g (fun x => k x * pb g f x)]
        simp only [L,M.position,pb_apply,smul_eq_mul,mul_comm]
  ext x
  exact congrFun e x

theorem rotate_smear (h : SYM T) (g : SL2) (i : Bool × Lab T) (f : SpaceTest)
    (hf : HasCompactSupport (⇑f : Momentum → ℂ)) (v : M.J.resolution.smooth) :
    M.Z.action.transform g ((M.Z.fields.smear i f).act v) =
    (M.Z.fields.smear (i.1,Fr.R.act g i.2) (actualShapePush (M.Z.action.position g) f)).act
      (M.Z.action.transform g v) := by
  obtain ⟨p,l⟩ := i
  obtain ⟨⟨V,z⟩,rfl⟩ := Submodule.Quotient.mk_surjective _ l
  change M.Z.action.transform g ((M.Z.fields.smear (p,lab T V z) f).act v) =
    (M.Z.fields.smear (p,Fr.R.act g (lab T V z)) _).act _
  rw [pushed,Fr.act g (cA g) V z (cA_val g)]
  have hg : HasCompactSupport ⇑(pb g f) :=
    HasCompactSupport.comp_homeomorph hf (lorE g⁻¹).toHomeomorph
  let u := WardLib.ModelCharges.low M v
  have tv : (M.Z.action.transform g v : T.H) = (lo T g u : T.H) := M.lor g v
  have part_eq : part T p (T.rot (g,cA g) V) = T.rot (g,cA g) (part T p V) := by
    simp only [part,map_smul,map_add,par_rot]
  apply Subtype.ext
  change (M.Z.action.motion g).W ((M.Z.fields.smear (p,lab T V z) f).act v) = _
  rw [M.lor,WardLib.ModelPinned.smear_pinned M p V z f hf v u rfl,
    WardLib.ModelPinned.smear_pinned M p _ z (pb g f) hg _ (lo T g u) tv,part_eq]
  exact congrArg (fun Y : Module.End ℂ T.U.smooth => (Y u : T.H))
    (ext_lor h g (part T p V) (if p then 0 else z) f)

theorem shift_smear (i : Bool × Lab T) (f : SpaceTest)
    (hf : HasCompactSupport (⇑f : Momentum → ℂ)) (y : Momentum) (v : M.J.resolution.smooth) :
    M.J.translate y ((M.Z.fields.smear i f).act v) =
      (M.Z.fields.smear i (actualTestShift y f)).act (M.J.translate y v) := by
  rw [actualContinuumSmear_shift M.Z i f hf]
  change _ = M.J.translate y ((M.Z.fields.smear i f).act
    (M.J.translate (-y) (M.J.translate y v)))
  rw [M.J.translate_back]

theorem center_smear (i : Bool × Lab T) (f : SpaceTest)
    (hf : HasCompactSupport (⇑f : Momentum → ℂ)) :
    (M.Z.fields.smear (i.1,Fr.R.act (-1) i.2) f).act =
      if M.Z.fields.parity i then -(M.Z.fields.smear i f).act else (M.Z.fields.smear i f).act := by
  have s (l : Lab T) : Fr.R.act (-1) l = Fr.P.sign l := by
    obtain ⟨⟨V,z⟩,rfl⟩ := Submodule.Quotient.mk_surjective _ l
    exact (Fr.act (-1) (-1) V z conj_neg_one).trans (Fr.sign V z).symm
  have t (p : Bool) (l : Lab T) :
      (M.Z.fields.smear (p,l) f).act =
        M.F.smear (M.C.test f).1 p l + Complex.I • M.F.smear (M.C.test f).2 p l := by
    rw [← M.label,← M.C.sample f hf]
  obtain ⟨p,l⟩ := i
  rw [M.parity,s,t,t,Fr.P.test,Fr.P.test]
  cases p <;> simp
  exact add_comm _ _

#print axioms SectorGap.Register.pushed
#print axioms SectorGap.Register.rotate_smear
#print axioms SectorGap.Register.center_smear

end SectorGap.Register
