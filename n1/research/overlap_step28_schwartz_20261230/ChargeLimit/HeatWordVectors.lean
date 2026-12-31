import ChargeLimit.HeatAdjoints
import ChargeLimit.HeatFixed

/-! The regularized vectors are Cauchy in the original Hilbert norm.
Each letter on either side may have its own vanishing radius. -/
noncomputable section
open Paper MeasureTheory Filter Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Heat
open Ordered Tubes
open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open Physical GNS
variable {K : Flow E} {A : Rows K} {r : ℝ}

variable {ι : Type*} {b : Filter ι} {p q : ι → ℕ → ℝ}

lemma Shrinks.comp {ι' : Type*} {b' : Filter ι'} {g : ι' → ι}
    (hp : Shrinks b p) (hg : Tendsto g b' b) : Shrinks b' (fun u => p (g u)) :=
  fun i => (hp i).comp hg

def uniform (n : ℕ) (_ : ℕ) := node n

lemma shrinks_uniform : Shrinks atTop uniform := fun _ => node_tendsto

lemma scale_node (n : ℕ) : Scale (node n) := ⟨node_pos n,(node_lt n).le⟩

namespace Reflected
variable (ha : Reflected A) (V : UnitEnd K)
include ha

theorem pair_limit (hp : Shrinks b p) (hq : Shrinks b q) (u v : Word) :
    Tendsto (fun i => ⟪A.run (p i) u V.vec,A.run (q i) v V.vec⟫_ℂ) b
      (𝓝 (entry (A.data V.ends).moment u v)) := by
  induction u generalizing p q v with
  | nil => exact A.run_limit V.strong hq v
  | cons a u ih =>
    rcases a with ⟨l,f⟩
    rw [entry]
    have hs := tendsto_finsetSum Finset.univ fun j _ =>
      (ih hp.tail (hp.push hq) ((j,mirror f)::v)).const_mul (conjugation l j)
    refine hs.congr' ?_
    filter_upwards [(hp 0).eventually eventually_scale] with i hi
    rw [Rows.run]
    exact (ha.pair hi l f (A.run (fun k => p i (k+1)) u V.vec)
      (A.run (q i) v V.vec)).symm

theorem distance (hp : Shrinks b p) (hq : Shrinks b q) (w : Word) :
    Tendsto (fun i => dist (A.run (p i) w V.vec) (A.run (q i) w V.vec)) b (𝓝 0) := by
  have hh := (((Complex.continuous_re.tendsto _).comp (ha.pair_limit V hp hp w w)).sub
    (((Complex.continuous_re.tendsto _).comp (ha.pair_limit V hp hq w w)).const_mul 2)).add ((Complex.continuous_re.tendsto _).comp (ha.pair_limit V hq hq w w))
  rw [show ∀ a : ℝ, a - 2 * a + a = 0 by intro a; ring] at hh
  have he : Tendsto (fun i => ‖A.run (p i) w V.vec - A.run (q i) w V.vec‖ ^ 2) b (𝓝 0) := by
    simp_rw [norm_sub_sq (𝕜:=ℂ),← inner_self_eq_norm_sq (𝕜:=ℂ)]
    exact hh
  simpa only [dist_eq_norm,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using he.sqrt

theorem cauchy (w : Word) : CauchySeq fun n => A.run (uniform n) w V.vec := by
  rw [cauchySeq_iff_tendsto_dist_atTop_0,← prod_atTop_atTop_eq]
  exact ha.distance V (shrinks_uniform.comp tendsto_fst) (shrinks_uniform.comp tendsto_snd) w

end Reflected

namespace Rows
variable (A : Rows K) (V : UnitEnd K)

def vector (w : Word) : E := limUnder atTop fun n => A.run (uniform n) w V.vec

def prepare := Finsupp.linearCombination ℂ (A.vector V)

omit [CompleteSpace E] in
@[simp] lemma prepare_ket (w : Word) : A.prepare V (ket w) = A.vector V w := by
  simp [prepare,ket]

end Rows

namespace Reflected
variable (ha : Reflected A) (V : UnitEnd K)
include ha

theorem vector_limit (hp : Shrinks b p) (w : Word) :
    Tendsto (fun i => A.run (p i) w V.vec) b (𝓝 (A.vector V w)) := by
  rw [← map_snd_prod (atTop : Filter ℕ) b,tendsto_map'_iff]
  exact ((ha.cauchy V w).tendsto_limUnder.comp tendsto_fst).congr_dist
    (ha.distance V (shrinks_uniform.comp tendsto_fst) (hp.comp tendsto_snd) w)

theorem vector_pair (u v : Word) :
    ⟪A.vector V u,A.vector V v⟫_ℂ = entry (A.data V.ends).moment u v :=
  tendsto_nhds_unique ((ha.vector_limit V shrinks_uniform u).inner (𝕜:=ℂ)
    (ha.vector_limit V shrinks_uniform v)) (ha.pair_limit V shrinks_uniform shrinks_uniform u v)

theorem gram_pair (P Q : Formal) :
    ⟪A.prepare V P,A.prepare V Q⟫_ℂ = gram (entry (A.data V.ends).moment) P Q :=
  pairing_of_basis _ _ (ha.vector_pair V) P Q

theorem positive : Positive (entry (A.data V.ends).moment) :=
  positive_of_basis _ _ (ha.vector_pair V)

end Reflected
end ChargeLimit.Heat
