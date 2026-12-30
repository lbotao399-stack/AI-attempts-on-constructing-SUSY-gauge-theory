import FockTransport

set_option autoImplicit false
noncomputable section
open Majorana1655
namespace Actual1655.Transport

/-- Mixing as a linear map from the finite coefficient space into all mass functions. -/
def mixLinear (d : ℕ) : (Fin (d+1) → ℂ) →ₗ[ℂ] (ℂ → ℂ) where
  toFun f m := ∑ j : Fin (d+1), f j * (m^j.val * (1-m)^(d-j.val))
  map_add' f g := by
    funext m
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c f := by
    funext m
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem mixLinear_eq (d : ℕ) (f : ℕ → ℂ) :
    mixLinear d (fun j => f j.val) = mix d f := by
  funext m
  exact Fin.sum_univ_eq_sum_range (fun j => f j * (m^j * (1-m)^(d-j))) (d+1)

theorem mixLinear_injective (d : ℕ) : Function.Injective (mixLinear d) := by
  let ext (f : Fin (d+1) → ℂ) (j : ℕ) := if hj : j < d+1 then f ⟨j,hj⟩ else 0
  have app (f : Fin (d+1) → ℂ) (j : Fin (d+1)) : ext f j.val = f j := by
    dsimp only [ext]
    rw [dif_pos j.isLt]
  have eq (f : Fin (d+1) → ℂ) : mix d (ext f) = mixLinear d f := by
    rw [← mixLinear_eq]
    exact congrArg (mixLinear d) (funext (app f))
  intro f g h
  funext j
  have hm := (eq f).trans (h.trans (eq g).symm)
  exact (app f j).symm.trans ((mix_unique d _ _ hm j.val (Nat.le_of_lt_succ j.isLt)).trans (app g j))

/-- Pointwise continuity in the configuration at every fixed mass recovers
continuity of each undivided saturation test. -/
theorem saturation_on {X : Type} [TopologicalSpace X] {d : ℕ}
    (s : Set X) (p : X → Expansion ℂ d)
    (hc : ∀ m : ℂ, ContinuousOn (fun x => rawPolynomial (p x) m) s) (g : ℕ → ℂ) :
    ContinuousOn (fun x => saturation (p x) g) s := by
  let a (x : X) (j : Fin (d+1)) := saturation (p x) (unitAt j.val)
  have emb := LinearMap.isClosedEmbedding_of_injective
    (LinearMap.ker_eq_bot.mpr (mixLinear_injective d))
  have ha : ContinuousOn a s := by
    apply emb.isEmbedding.continuousOn_iff.mpr
    have eq : (mixLinear d) ∘ a = fun x m => rawPolynomial (p x) m := by
      funext x
      exact mixLinear_eq d (fun j => saturation (p x) (unitAt j))
    rw [eq]
    exact continuousOn_pi.mpr hc
  have e : (fun x => saturation (p x) g) =
      fun x => ∑ j ∈ Finset.range (d+1), saturation (p x) (unitAt j) * g j :=
      funext (fun x => saturation_finite (p x) g)
  rw [e]
  refine continuousOn_finsetSum _ fun j hj => ?_
  exact (continuousOn_pi.mp ha ⟨j, Finset.mem_range.mp hj⟩).mul (continuousOn_const (c:=g j))

theorem mass_test_on {X : Type} [TopologicalSpace X] {d : ℕ}
    (s : Set X) (p : X → Expansion ℂ d)
    (hc : ∀ m : ℂ, ContinuousOn (fun x => rawPolynomial (p x) m) s) (g : ℕ → ℂ) :
    ContinuousOn (fun x => mass (p x) g) s := by
  have e : (fun x => mass (p x) g) = fun x => saturation (p x) (fun j => diffs (d-j) g j) :=
    funext (fun x => mass_transform complexLaws.toLaws (p x) g)
  rw [e]
  exact saturation_on s p hc _

#print axioms mixLinear_eq
#print axioms mixLinear_injective
#print axioms saturation_on
#print axioms mass_test_on

end Actual1655.Transport
