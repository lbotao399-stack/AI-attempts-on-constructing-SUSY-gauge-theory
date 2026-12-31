import ChargeLimit.ChannelColumn

/-! The three-slot identity holds infinitesimally on every oriented coordinate plane. -/
noncomputable section
open Paper Matrix Complex
namespace ChargeLimit.Channel.Color
variable {i j k a b c : C}

abbrev Trio := C → C → C → ℂ

def Invariant₃ (F : Trio) : Prop :=
  ∀ g : SU2, ∀ a b c : C, col (Paper.adjoint g) a (fun i =>
    col (Paper.adjoint g) b (fun j => col (Paper.adjoint g) c (F i j))) = F a b c

def variation (F : Trio) (a b c : C) : Rep →ₗ[ℂ] ℂ :=
  colMap a (fun i => F i b c) + (colMap b (fun j => F a j c) + colMap c (F a b))

variable {F : Trio}

lemma Invariant₃.gen_zero (h : Invariant₃ F) (a b c p : C) :
    variation F a b c (gen p) = 0 := by
  have hd (i j : C) := slope p c (fun k => hasDerivAt_const (0:ℝ) (F i j k))
  have ht := slope p a (fun i => slope p b (hd i))
  simp only [arc_zero,adjoint_one,col_one,add_zero] at ht
  exact ht.unique ((hasDerivAt_const _ (F a b c)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => h (arc p t) a b c))

theorem Invariant₃.plane_zero (h : Invariant₃ F) (i j a b c : C) :
    ((if j = a then F i b c else 0) - (if i = a then F j b c else 0)) +
    (((if j = b then F a i c else 0) - (if i = b then F a j c else 0)) +
    ((if j = c then F a b i else 0) - (if i = c then F a b j else 0))) = 0 := by
  have hh : variation F a b c (plane i j) = 0 :=
    generators (LinearMap.ker (variation F a b c)) (h.gen_zero a b c) i j
  simpa only [variation,LinearMap.add_apply,colMap,LinearMap.coe_mk,
    AddHom.coe_mk,col_plane] using hh

end ChargeLimit.Channel.Color
