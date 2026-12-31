import ChargeLimit.WordPairing
import ChargeLimit.Descent

/-! The unbounded fields preserve exactly the radical that is
divided out. Adjoint identities and the polynomial domain are
conclusions, not preassigned operator data. -/
noncomputable section
open Paper
open scoped InnerProductSpace
namespace ChargeLimit.GNS.Space
open Physical
variable {m : Word → ℂ} (R : Space (entry m)) (l : Paper.Field) (f : Test)

lemma adjoint_form (u v : Formal) :
    ⟪R.embed (prepend l f u), R.embed v⟫_ℂ =
      ⟪R.embed u, R.embed (reverseField l f v)⟫_ℂ := by
  refine extends_pair (A:=R.embed.comp (prepend l f)) (B:=R.embed)
    (C:=R.embed) (D:=R.embed.comp (reverseField l f)) ?_ u v
  intro a b
  simp only [LinearMap.comp_apply,prepend_ket,reverseField,LinearMap.sum_apply,LinearMap.smul_apply,
    map_sum,map_smul,inner_sum,inner_smul_right,R.pairing,gram_ket,entry]

include R in
lemma prepend_stable : Stable (entry m) (prepend l f) := by
  intro u hu v
  rw [← R.pairing,R.adjoint_form,R.pairing]
  exact hu _

def field : Module.End ℂ R.domain := R.act (prepend l f)

@[simp] lemma field_vector (v : Formal) :
    R.field l f (R.vector v) = R.vector (prepend l f v) :=
  R.act_vector (R.prepend_stable l f) v

lemma field_ket (w : Word) :
    R.field l f (R.vector (ket w)) = R.vector (ket ((l,f)::w)) := by
  rw [field_vector,prepend_ket]

lemma adjoint (g : Test) (u v : R.domain) (h : ∀ x, g x = star (f x)) :
    ⟪(R.field l f u:R.H),(v:R.H)⟫_ℂ =
      ∑ j, conjugation l j * ⟪(u:R.H),(R.field j g v:R.H)⟫_ℂ := by
  obtain ⟨u,rfl⟩ := R.onto u
  obtain ⟨v,rfl⟩ := R.onto v
  have he : g = mirror f := SchwartzMap.ext h
  simp only [he,field_vector,vector_val,adjoint_form,reverseField,LinearMap.sum_apply,
    LinearMap.smul_apply,map_sum,map_smul,inner_sum,inner_smul_right]

def Ω : R.domain := R.vector (ket [])

def product (R : Space (entry m)) (w : Word) : R.domain :=
  w.foldr (fun a v => R.field a.1 a.2 v) R.Ω

lemma product_eq (w : Word) : R.product w = R.vector (ket w) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change R.field a.1 a.2 (R.product w) = _
    rw [ih,field_ket]

lemma cyclic : Dense (Submodule.span ℂ (Set.range fun w => (R.product w:R.H)) : Set R.H) := by
  refine R.dense.mono ?_
  rintro _ ⟨v,rfl⟩
  let D := Submodule.span ℂ (Set.range fun w => (R.product w:R.H))
  change R.embed v ∈ D
  induction v using atom_induction with
  | hz => rw [map_zero]; exact D.zero_mem
  | ha u v hu hv => rw [map_add]; exact D.add_mem hu hv
  | hs z w =>
    rw [map_smul]
    exact D.smul_mem z (Submodule.subset_span ⟨w,by simp only [R.product_eq,R.vector_val]⟩)

@[simp] lemma vacuum_expectation (w : Word) :
    ⟪(R.Ω:R.H),(R.product w:R.H)⟫_ℂ = m w := by
  rw [Ω,product_eq,vector_val,vector_val,R.pairing,gram_ket,entry]

lemma vacuum_unit (h : m [] = 1) : ‖(R.Ω:R.H)‖ = 1 := by
  have hh : ⟪(R.Ω:R.H),(R.Ω:R.H)⟫_ℂ = 1 := (R.vacuum_expectation []).trans h
  have hs := inner_self_eq_norm_sq (𝕜:=ℂ) (R.Ω:R.H)
  rw [hh,RCLike.one_re] at hs
  nlinarith [norm_nonneg (R.Ω:R.H)]

end ChargeLimit.GNS.Space
