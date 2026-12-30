import IrCoefficient
import IrScalar
import IrExtend
import WardLib.ModelPoint
import XuGap.AmbientNet

/-!
# From the compact-field weak commutant to the full ambient algebra

The weak scalar-commutant theorem of PR 1813 applies to the compact
GoT fields. A bounded operator in the commutant of the registered
ambient algebra preserves graphs. Its image of a core vector need
not lie on the core. We pass to weak matrix elements before adding the
two parity slots. This proves irreducibility on the same Hilbert space
without assuming a spectral gap, a clustering rate, or a superselection
rule which discards odd fields.
-/

noncomputable section
open scoped InnerProductSpace ComplexConjugate
open GoT GoT.Ward XuGap Set LocalCommutant
open GoT.WardLib.ModelCharges GoT.WardLib.ModelPinned GoT.WardLib.ModelPoint

namespace SectorGap.Pure

variable {T : Theory} (h : SYM T) (M : Model T)

/-- Both the field and its formal adjoint are tested on compact smears.
No invariance of the unbounded core under B is needed. -/
theorem weak_scalar (h : SYM T) {B : T.H →L[ℂ] T.H} (b : Single T B) :
    ∃ c : ℂ, B = c • (1 : T.H →L[ℂ] T.H) := by
  have k := single_to_poly h b
  obtain ⟨c,hc⟩ := scalar_vacuum h k
  exact ⟨c,vacuum_scalar h k hc⟩

def raise (v : T.U.smooth) : M.J.resolution.smooth := ⟨v,M.smooth.symm ▸ v.2⟩

def component (V : T.L) (f : Test) (p : Bool) :=
  M.Z.fields.smear (p,lab T V 0) f

theorem both (V : T.L) {f : Test} (hf : HasCompactSupport f) (v : T.U.smooth) :
    ((component M V f false).act (raise M v) : T.H) +
    ((component M V f true).act (raise M v) : T.H) = (T.field V f v : T.H) := by
  unfold component
  rw [smear_pinned M false V 0 f hf (raise M v) v rfl,
    smear_pinned M true V 0 f hf (raise M v) v rfl,ext_apply,ext_apply]
  simp only [ite_self,zero_mul,zero_smul,add_zero]
  rw [← Submodule.coe_add,← LinearMap.add_apply,← LinearMap.add_apply,← map_add,part_add]

include h in
theorem back (V : T.L) {f g : Test} (hf : HasCompactSupport f) (e : ∀ x, g x = conj (f x))
    (w : T.U.smooth) :
    ((component M V f false).back (raise M w) : T.H) +
    ((component M V f true).back (raise M w) : T.H) = (T.field (T.star V) g w : T.H) := by
  apply sub_eq_zero.mp
  apply M.J.resolution.dense.eq_zero_of_inner_left (𝕜 := ℂ)
  intro x
  let v := low M x
  change ⟪_,(raise M v : T.H)⟫_ℂ = _
  have adj (p : Bool) :
      ⟪((component M V f p).back (raise M w) : T.H),(raise M v : T.H)⟫_ℂ =
      ⟪(w : T.H),((component M V f p).act (raise M v) : T.H)⟫_ℂ := by
    rw [← inner_conj_symm, ← (component M V f p).formal,inner_conj_symm]
    rfl
  rw [inner_sub_left,sub_eq_zero,inner_add_left,adj,adj,← inner_add_right,both M V hf]
  exact h.field_star V f g e v w

include h in
theorem single_of_net (N : AmbientNet M.Z.fields) {B : T.H →L[ℂ] T.H}
    (c : commutesWithSet (N.alg univ) B) : Single T B := by
  intro V f g hf e v _ w _
  have one (p : Bool) :
      ⟪B ((component M V f p).act (raise M v) : T.H),(w : T.H)⟫_ℂ =
      ⟪B (v : T.H),((component M V f p).back (raise M w) : T.H)⟫_ℂ := by
    have a := N.affiliated (p,lab T V 0) f hf univ isOpen_univ (subset_univ _) B c
    exact (component M V f p).closure_back M.J.resolution.dense (raise M w) _ _
      (a _ _ ((component M V f p).closure_act M.J.resolution.dense (raise M v)))
  rw [← inner_conj_symm,← both M V hf,map_add,inner_add_left,one,one,← inner_add_right,
    back h M V hf e,inner_conj_symm]

include h in
theorem whole (N : AmbientNet M.Z.fields) : N.alg univ = ⊤ := by
  apply top_unique
  intro X _
  apply N.closed _ isOpen_univ X
  intro B c
  obtain ⟨z,rfl⟩ := weak_scalar h (single_of_net h M N c)
  show X * (z • (1 : T.H →L[ℂ] T.H)) = (z • (1 : T.H →L[ℂ] T.H)) * X
  rw [mul_smul_comm,smul_mul_assoc,mul_one,one_mul]

end SectorGap.Pure

#print axioms SectorGap.Pure.weak_scalar
#print axioms SectorGap.Pure.single_of_net
#print axioms SectorGap.Pure.whole
