import ChargeLimit.MatrixCommute
import ChargeLimit.JointAlgebra

/-! A product of the form u† v in formal words. Its compression
is the Gram operator of the two vacuum maps. This positivity
identity is distinct from multiplying two compressed operators. -/
noncomputable section
open Paper WeakDual
open scoped InnerProductSpace
namespace ChargeLimit.GNS
open Physical

def gramWord (u v : Formal) : Formal :=
  u.sum fun w a => v.sum fun t b => (star a * b) • back w (ket t)

lemma back_entry (m : Word → ℂ) (u v : Word) :
    readSum m (back u (ket v)) = entry m u v := by
  induction u generalizing v with
  | nil => exact read_ket _ _
  | cons e u ih =>
    rcases e with ⟨l,f⟩
    simp only [entry,back,Module.End.mul_apply,reverseField,LinearMap.sum_apply,
      LinearMap.smul_apply,prepend_ket,map_sum,map_smul,ih,smul_eq_mul]

lemma gramWord_read (m : Word → ℂ) (u v : Formal) :
    readSum m (gramWord u v) = gram (entry m) u v := by
  simp only [gramWord,gram,Finsupp.sum,map_sum,map_smul,back_entry,smul_eq_mul]

end ChargeLimit.GNS

namespace ChargeLimit.Vacua.Family
open Physical Ordered GNS
variable {T : QuantumTheory} {W : SectorBase T} (F : Family W)

def joint : Spectral.Joint Word (Fixed W) where
  op := F.matrix
  commutes := F.commute
  adjoints i j := by rw [F.matrix_star]; exact F.symbol_commute _ _

abbrev Point := F.joint.Point

def package : Formal →ₗ[ℂ] F.joint.algebra :=
  Finsupp.linearCombination ℂ F.joint.element

@[simp] lemma package_ket (w : Word) : F.package (ket w) = F.joint.element w := by
  simp [package,ket]

lemma package_val (v : Formal) : (F.package v).val = F.symbol v := by
  induction v using atom_induction with
  | hz => rw [map_zero,map_zero]; rfl
  | ha _ _ ih ik => rw [map_add,map_add,← ih,← ik]; rfl
  | hs z w => rw [map_smul,map_smul,package_ket,symbol_ket]; rfl

lemma package_inner (v : Formal) (x y : Fixed W) :
    ⟪x,(F.package v).val y⟫_ℂ = readSum (F.reading x y) v := by
  rw [package_val]
  induction v using atom_induction with
  | hz => simp
  | ha _ _ ih ik => rw [map_add,map_add,add_apply,inner_add_right,ih,ik]
  | hs z w =>
    rw [map_smul,map_smul,symbol_ket,read_ket,smul_apply,inner_smul_right,smul_eq_mul]
    rfl

lemma gram_inner (u v : Formal) (x y : Fixed W) :
    ⟪x,(F.package (gramWord u v)).val y⟫_ℂ = ⟪F.lift u x,F.lift v y⟫_ℂ := by
  rw [package_inner,gramWord_read,F.gram_eq]

lemma gram_star (u v : Formal) : star (F.package (gramWord u v)) = F.package (gramWord v u) := by
  apply Subtype.ext
  change star (F.package _).val = _
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,
    ← star_inner_eq,F.gram_inner,F.gram_inner,star_inner_eq]

def value (φ : F.Point) (w : Word) : ℂ := φ (F.joint.element w)

lemma package_read (φ : F.Point) (v : Formal) : φ (F.package v) = readSum (F.value φ) v := by
  induction v using atom_induction with
  | hz => simp
  | ha _ _ ih ik => rw [map_add,map_add,map_add,ih,ik]
  | hs z w =>
    simp only [map_smul,package_ket,read_ket]
    rfl

theorem positive (φ : F.Point) : Positive (entry (F.value φ)) := by
  constructor
  · intro u v
    have he := congrArg (fun b => φ b) (F.gram_star (ket u) (ket v))
    simpa only [map_star,F.package_read,gramWord_read,gram_ket] using he
  intro u
  rw [← gramWord_read,← package_read]
  apply F.joint.nonneg
  intro x
  rw [gram_inner]
  exact (sq_nonneg _).trans_eq (inner_self_eq_norm_sq (𝕜:=ℂ) _).symm

end ChargeLimit.Vacua.Family
