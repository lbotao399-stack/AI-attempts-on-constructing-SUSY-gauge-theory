import ChargeLimit.Channels
import ChargeLimit.Rigidity

/-! Changes of the three complex coefficients at fixed Wightman data. -/
noncomputable section
open Paper
namespace ChargeLimit.Physical
open Monomials

abbrev Fit := Fin 3 → ℂ

lemma combine {E : Type*} [AddCommGroup E] [Module ℂ E] (F : ℂ → ℂ → E)
    (h : ∀ z y, F z y = z • F 1 0 + y • F 0 1) (x d : Fit) (r : ℂ) :
    F (x 0 + r * d 0) (x 1 + r * d 1) =
      F (x 0) (x 1) + r • F (d 0) (d 1) := by
  rw [h,h (x 0),h (d 0),add_smul,add_smul,mul_smul,mul_smul,smul_add]
  abel

lemma combine_star {E : Type*} [AddCommGroup E] [Module ℂ E] (F : ℂ → ℂ → E)
    (h : ∀ z y, F z y = star z • F 1 0 + star y • F 0 1) (x d : Fit) (r : ℂ) :
    F (x 0 + r * d 0) (x 1 + r * d 1) =
      F (x 0) (x 1) + star r • F (d 0) (d 1) := by
  rw [h,h (x 0),h (d 0),star_add,star_add,star_mul',star_mul',
    add_smul,add_smul,mul_smul,mul_smul,smul_add]
  abel

variable (T : QuantumTheory) (x d : Fit) (r : ℂ)
lemma left_mix (α : Fin 2) :
    leftTest T (x 0 + r * d 0) (x 1 + r * d 1) α =
      leftTest T (x 0) (x 1) α + r • leftTest T (d 0) (d 1) α :=
  combine (fun z y => leftTest T z y α) (fun z y => split_left T z y α) x d r

lemma right_mix (β : Fin 2) :
    rightTest T (x 0 + r * d 0) (x 1 + r * d 1) β =
      rightTest T (x 0) (x 1) β + star r • rightTest T (d 0) (d 1) β :=
  combine_star (fun z y => rightTest T z y β) (fun z y => split_right T z y β) x d r

lemma div_mix (α : Fin 4) (f : Test) :
    divCurrent T (x 0 + r * d 0) (x 1 + r * d 1) α f =
      divCurrent T (x 0) (x 1) α f + r • divCurrent T (d 0) (d 1) α f :=
  combine (fun z y => divCurrent T z y α f) (fun z y => split_div T z y α f) x d r

lemma single_mix (α : Fin 2) (n : ℕ) (b : Bool) (f : Test) :
    singleAt T (x 0 + r * d 0) (x 1 + r * d 1) α n b f =
      singleAt T (x 0) (x 1) α n b f + r • singleAt T (d 0) (d 1) α n b f :=
  combine (fun z y => singleAt T z y α n b f) (fun z y => split_single T z y α n b f) x d r

lemma variation_mix (α : Fin 2) (b : Bool) (f : Test) (u v : T.domain) :
    variation T (x 2 + r * d 2) α b f u v =
      variation T (x 2) α b f u v + r * variation T (d 2) α b f u v := by
  rw [variation_scale,variation_scale T (x 2),variation_scale T (d 2),add_mul,mul_assoc]

end ChargeLimit.Physical
