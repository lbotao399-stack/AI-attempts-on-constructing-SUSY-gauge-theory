import GaussianExchange
import PairDifference

/-! Plücker identity for the doubled physical kernel, with any common
ordered spectator word. The normalization divides only by σ's fixed
orientation constant. -/
namespace Paper.Occupied
open Matrix
noncomputable section

variable {N : ℕ+} (cut : Lattice N) (U : GaugeField N)

private theorem first_exchange_gen (i : Component N) :
    subst first (gen i) = gen (Sum.inl i) := by
  rw [subst_gen]
  simp [first, Matrix.one_apply]

private theorem first_exchange_word (v : List (Component N)) :
    subst first (word v) = word (v.map Sum.inl) := by
  induction v with
  | nil => simp [word]
  | cons i v ih =>
    have hc {n : Type} [DecidableEq n] [Fintype n] (p : n) (s : List n) :
        word (p :: s) = gen p * word s := by simp [word]
    rw [hc,map_mul,first_exchange_gen,ih,List.map_cons,hc]

theorem fiber_plucker (v : List (Component N)) (i j k l : Component N) :
    let A := fun u => fiber cut U (word v * u) / sigmaConstant N
    A 1 * A (gen i * gen j * gen k * gen l) =
      A (gen i * gen j) * A (gen k * gen l) -
      A (gen i * gen k) * A (gen j * gen l) +
      A (gen i * gen l) * A (gen j * gen k) := by
  let f : Grass (Component N ⊕ Component N) →ₗ[ℂ] ℂ :=
    berezinOn.comp (LinearMap.mulLeft ℂ (gaussianOn (kernel cut U)))
  have hf : ∀ p x, f (deriv p x + x * slopeForm (kernel cut U) p) = 0 := by
    apply (gaussian_iff _ _).mpr
    intro x
    simp only [f,LinearMap.comp_apply,LinearMap.mulLeft_apply]
    rw [gaussian_commute _ Paper.top,gaussian_top,berezin_top,one_mul]
  have hp := gaussian_plucker _ f hf (v.map Sum.inl)
    (Sum.inl i) (Sum.inl j) (Sum.inl k) (Sum.inl l)
  dsimp only
  simp only [fiber_apply,map_mul,map_one,first_exchange_gen,first_exchange_word,
    div_mul_div_comm,← sub_div,← add_div]
  dsimp only [f,LinearMap.comp_apply,LinearMap.mulLeft_apply] at hp
  exact congrArg (fun z : ℂ => z / (sigmaConstant N * sigmaConstant N)) hp

private theorem deriv_first_exchange (x : Grassmann N) (p : Component N) :
    deriv (Sum.inl p) (subst first x) = subst first (deriv p x) ∧
    deriv (Sum.inr p) (subst first x) = 0 := by
  induction x using grass_induction with
  | one => simp [deriv_one]
  | add x y a b => simp only [map_add,a.1,a.2,b.1,b.2,add_zero,and_self]
  | smul c x a => simp only [map_smul,a.1,a.2,smul_zero,and_self]
  | mul x q a =>
    simp only [map_mul,first_exchange_gen,deriv_gen,a.1,a.2,Sum.inl.injEq,
      reduceCtorEq,if_false,zero_mul,sub_zero,map_sub,apply_ite (subst first),map_zero,and_self]

/-- The normalized doubled fiber satisfies the exchange identity on the
first copy, including an arbitrary common spectator word. -/
theorem fiber_word_exchange (v : List (Component N)) (x y : Grassmann N) :
    let A := fun u => fiber cut U (word v * u) / sigmaConstant N
    (∑ p, A (deriv p x) * A (y * gen p)) +
      (∑ p, A (x * gen p) * A (deriv p y)) = 0 := by
  let f : Grass (Component N ⊕ Component N) →ₗ[ℂ] ℂ :=
    berezinOn.comp (LinearMap.mulLeft ℂ (gaussianOn (kernel cut U)))
  have hf : ∀ p x, f (deriv p x + x * slopeForm (kernel cut U) p) = 0 := by
    apply (gaussian_iff _ _).mpr
    intro x
    simp only [f,LinearMap.comp_apply,LinearMap.mulLeft_apply]
    rw [gaussian_commute _ Paper.top,gaussian_top,berezin_top,one_mul]
  have he := gaussian_exchange_word _ f hf (v.map Sum.inl) (subst first x) (subst first y)
  simp only [Fintype.sum_sum_type,(deriv_first_exchange x _).1,(deriv_first_exchange y _).1,
    (deriv_first_exchange x _).2,(deriv_first_exchange y _).2,mul_zero,map_zero,zero_mul,
    Finset.sum_const_zero,add_zero] at he
  dsimp only
  simp only [fiber_apply,map_mul,first_exchange_word,first_exchange_gen,div_mul_div_comm,
    ← Finset.sum_div,← add_div]
  simp only [f,LinearMap.comp_apply,LinearMap.mulLeft_apply] at he
  rw [he,zero_div]

end
end Paper.Occupied
