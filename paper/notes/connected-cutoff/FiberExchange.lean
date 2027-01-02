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

end
end Paper.Occupied
