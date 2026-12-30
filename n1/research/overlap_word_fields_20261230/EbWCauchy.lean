import EbWGraph
import EbWSums

/-! Finite scalar bounds imply existence and independence of the
two-variable graph limit, including along unrelated approximating sequences. -/
noncomputable section
open Filter Topology Set
open scoped SchwartzMap ComplexConjugate
open GoT GoT.Theory FieldReconstruction OsReflection InsertionEstimate
namespace WordEstimate
variable {T : Theory} {I J : Type} {E : I → T.U.smooth} {K : Kernel T I}
variable {v w : T.U.smooth}

theorem difference {l : Filter J} {x y a b : J → I →₀ ℂ}
    (p : FiniteBound E K) (hx : Near E l x v) (hy : Near E l y w)
    (ha : Near E l a v) (hb : Near E l b w) (V : T.L) (f : Test) :
    Tendsto (fun n => ‖form (K V f) (y n) (x n) - form (K V f) (b n) (a n)‖)
      l (𝓝 0) := by
  obtain ⟨N,m,C,s,_,d⟩ := p V
  let D := C * s.sup (schwartzSeminormFamily ℂ E4 ℂ) f
  have r := (((hx N).sub (ha N)).norm.const_mul D).mul (hy m).norm
  have t := ((ha N).norm.const_mul D).mul ((hy m).sub (hb m)).norm
  have z := r.add t
  simp only [sub_self,norm_zero,mul_zero,zero_mul,add_zero] at z
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) z
  have l₁ := d f (x n - a n) (y n)
  have l₂ := d f (a n) (y n - b n)
  rw [sub_right,map_sub,map_sub,Submodule.coe_sub] at l₁
  rw [sub_left,map_sub,map_sub,Submodule.coe_sub] at l₂
  exact (norm_sub_le_norm_sub_add_norm_sub _ (form (K V f) (y n) (a n)) _).trans
    (add_le_add l₁ l₂)

theorem pair_limit {x y : ℕ → I →₀ ℂ}
    (p : FiniteBound E K) (hx : Near E atTop x v) (hy : Near E atTop y w)
    (V : T.L) (f : Test) :
    ∃ z, Tendsto (fun n => form (K V f) (y n) (x n)) atTop (𝓝 z) := by
  apply cauchySeq_tendsto_of_complete
  apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
  rw [← prod_atTop_atTop_eq]
  simp only [dist_eq_norm]
  exact difference p (hx.reindex tendsto_fst) (hy.reindex tendsto_fst)
    (hx.reindex tendsto_snd) (hy.reindex tendsto_snd) V f

theorem independent {x y a b : ℕ → I →₀ ℂ}
    (p : FiniteBound E K) (hx : Near E atTop x v) (hy : Near E atTop y w)
    (ha : Near E atTop a v) (hb : Near E atTop b w) (V : T.L) (f : Test) {z : ℂ}
    (h : Tendsto (fun n => form (K V f) (y n) (x n)) atTop (𝓝 z)) :
    Tendsto (fun n => form (K V f) (b n) (a n)) atTop (𝓝 z) := by
  have u := tendsto_zero_iff_norm_tendsto_zero.mpr (difference p hx hy ha hb V f)
  simpa only [sub_sub_cancel,sub_zero] using h.sub u

#print axioms WordEstimate.difference
#print axioms WordEstimate.pair_limit
#print axioms WordEstimate.independent
end WordEstimate
