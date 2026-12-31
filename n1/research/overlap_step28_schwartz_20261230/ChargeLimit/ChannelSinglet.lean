import ChargeLimit.ChannelColumn
import ChargeLimit.CloverLetter

/-! The adjoint has no invariant linear form and its bilinear singlet is exactly the color delta. -/
noncomputable section
open Paper Matrix Complex
namespace ChargeLimit.Channel.Color
variable {i j k a b c : C}

def Invariant₁ (f : C → ℂ) : Prop :=
  ∀ g : SU2, ∀ a, col (Paper.adjoint g) a f = f a

theorem single_zero {f : C → ℂ} (h : Invariant₁ f) : f = 0 := by
  funext a
  obtain ⟨d,ha,_⟩ := third a a
  have he (p : C) : colMap d f (gen p) = 0 := by
    have ht := slope p d (fun k => hasDerivAt_const (0:ℝ) (f k))
    simp only [add_zero] at ht
    exact ht.unique ((hasDerivAt_const _ (f d)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => h (arc p t) d))
  have hz : col (plane a d) d f = 0 :=
    generators (LinearMap.ker (colMap d f)) he a d
  simpa [col_plane,ha.symm] using hz

abbrev Pair := C → C → ℂ

def Invariant₂ (F : Pair) : Prop :=
  ∀ g : SU2, ∀ a b, col (Paper.adjoint g) a (fun i =>
    col (Paper.adjoint g) b (F i)) = F a b

variable {F : Pair}

lemma Invariant₂.plane_zero (h : Invariant₂ F) (i j a b : C) :
    ((if j = a then F i b else 0) - (if i = a then F j b else 0)) +
    ((if j = b then F a i else 0) - (if i = b then F a j else 0)) = 0 := by
  let L := colMap a (fun i => F i b) + colMap b (F a)
  have he (p : C) : L (gen p) = 0 := by
    have hd (i : C) := slope p b (fun k => hasDerivAt_const (0:ℝ) (F i k))
    have ht := slope p a hd
    simp only [arc_zero,adjoint_one,col_one,add_zero] at ht
    exact ht.unique ((hasDerivAt_const _ (F a b)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => h (arc p t) a b))
  have hh : L (plane i j) = 0 := generators (LinearMap.ker L) he i j
  simpa only [L,LinearMap.add_apply,colMap,LinearMap.coe_mk,AddHom.coe_mk,col_plane] using hh

def delta (z : ℂ) : Pair := fun a b => if a = b then z else 0

theorem Invariant₂.eq (h : Invariant₂ F) : F = delta (F 0 0) := by
  funext a b
  by_cases ha : a = b
  · subst b
    rw [delta,if_pos rfl]
    by_cases hz : a = 0
    · subst a; rfl
    simpa [hz,Ne.symm hz,← sub_eq_add_neg,sub_eq_zero] using
      (h.plane_zero a 0 0 a)
  obtain ⟨d,h₁,h₂⟩ := third a b
  simpa [delta,ha,h₁.symm,h₂] using h.plane_zero a d d b

theorem delta_invariant (z : ℂ) : Invariant₂ (delta z) := by
  intro g a b
  simp [col,delta,mul_ite,← mul_assoc,← Finset.sum_mul,Clover.columns,ite_mul]

theorem invariant₂_iff : Invariant₂ F ↔ ∃! z, F = delta z := by
  constructor
  · intro h
    refine ⟨F 0 0,h.eq,fun z hz => ?_⟩
    rw [hz,delta,if_pos rfl]
  · rintro ⟨z,rfl,_⟩
    exact delta_invariant z

end ChargeLimit.Channel.Color
