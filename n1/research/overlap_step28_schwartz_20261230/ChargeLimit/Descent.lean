import ChargeLimit.GNS

/-! Transfer of unbounded maps from formal sums to the polynomial
domain. Only invariance of the radical is needed. A representative
is used in the definition and eliminated in every application. -/
noncomputable section
open scoped InnerProductSpace
namespace ChargeLimit.GNS
open Physical
variable {K : MatrixEntry}

def Null (K : MatrixEntry) (u : Formal) : Prop := ∀ v, gram K u v = 0
def Stable (K : MatrixEntry) (A : End) : Prop := ∀ u, Null K u → Null K (A u)
def IsometryOn (K : MatrixEntry) (A : End) : Prop :=
  ∀ u v, gram K (A u) (A v) = gram K u v

namespace Space
variable (R : Space K)

def domain : Submodule ℂ R.H := R.embed.range
def vector : Formal →ₗ[ℂ] R.domain := R.embed.rangeRestrict

@[simp] lemma vector_val (u : Formal) : (R.vector u:R.H) = R.embed u := rfl

lemma onto : Function.Surjective R.vector :=
  LinearMap.range_eq_top.mp R.embed.range_rangeRestrict

lemma total : Dense (R.domain : Set R.H) := R.dense

def lift : R.domain →ₗ[ℂ] Formal :=
  (R.vector.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr R.onto)).choose

@[simp] lemma lift_spec (v : R.domain) : R.vector (R.lift v) = v :=
  DFunLike.congr_fun
    (R.vector.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr R.onto)).choose_spec v

lemma null_iff (u : Formal) : Null K u ↔ R.embed u = 0 := by
  constructor
  · intro h
    exact inner_self_eq_zero.mp ((R.pairing u u).trans (h u))
  · intro h v
    rw [← R.pairing,h,inner_zero_left]

include R in
lemma isometry_stable {A : End} (h : IsometryOn K A) : Stable K A := by
  intro u hu
  rw [R.null_iff]
  exact inner_self_eq_zero.mp ((R.pairing _ _).trans ((h _ _).trans (hu _)))

def act (A : End) : Module.End ℂ R.domain := R.vector.comp (A.comp R.lift)

lemma compatible {A : End} (h : Stable K A) {u v : Formal} (he : R.vector u = R.vector v) :
    R.vector (A u) = R.vector (A v) := by
  have hn : Null K (u-v) := (R.null_iff _).mpr (by
    rw [map_sub,sub_eq_zero]
    exact congrArg R.domain.subtype he)
  have hz := (R.null_iff _).mp (h _ hn)
  rw [map_sub,map_sub,sub_eq_zero] at hz
  exact Subtype.ext hz

lemma act_vector {A : End} (h : Stable K A) (u : Formal) :
    R.act A (R.vector u) = R.vector (A u) :=
  R.compatible h (R.lift_spec _)

lemma scalar_eq {A B : End} (hA : Stable K A) (hB : Stable K B)
    (h : ∀ u v, gram K u (A v) = gram K u (B v)) : R.act A = R.act B := by
  apply LinearMap.ext
  intro v
  obtain ⟨v,rfl⟩ := R.onto v
  rw [R.act_vector hA,R.act_vector hB]
  apply Subtype.ext
  exact R.dense.eq_of_inner_right ℂ (fun u =>
    (R.pairing _ _).trans ((h u v).trans (R.pairing _ _).symm))

end Space
end ChargeLimit.GNS
