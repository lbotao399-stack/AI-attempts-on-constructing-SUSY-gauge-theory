import ChargeLimit.Total
import ChargeLimit.Radii
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional

/-! A single countable family for all sectors. We adapt the compact-ball
jet embedding of LatticeDag.Compact (blob 09063bb4, lines 149–208).
Here the output is density in the full Schwartz topology on each ball. -/
noncomputable section
open Paper Filter Set Metric Function TopologicalSpace
open scoped Topology ContDiff SchwartzMap
namespace ChargeLimit.Physical

theorem separable_ball (n : ℕ) :
    ∃ E : Set Test, E ⊆ supported n ∧ E.Countable ∧ supported n ⊆ closure E := by
  let K : Set X := closedBall (0:X) (n:ℝ)
  let D := supported n
  letI : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  haveI : ∀ j : ℕ, FiniteDimensional ℝ (X [×j]→L[ℝ] ℂ) := fun j =>
    Module.Finite.of_injective (ContinuousMultilinearMap.toMultilinearMapLinear :
      (X [×j]→L[ℝ] ℂ) →ₗ[ℝ] MultilinearMap ℝ (fun _ : Fin j => X) ℂ)
      ContinuousMultilinearMap.toMultilinearMap_injective
  haveI : ∀ j : ℕ, ProperSpace (X [×j]→L[ℝ] ℂ) := fun _ => FiniteDimensional.proper ℝ _
  haveI : ∀ j : ℕ, SecondCountableTopology (X [×j]→L[ℝ] ℂ) := fun _ => inferInstance
  let J : D → ∀ j : ℕ, C(K, X [×j]→L[ℝ] ℂ) := fun f j =>
    ⟨fun x => iteratedFDeriv ℝ j f.val x,
      ((f.val.smooth ⊤).continuous_iteratedFDeriv (by exact_mod_cast le_top)).comp
        continuous_subtype_val⟩
  letI : TopologicalSpace D := TopologicalSpace.induced J inferInstance
  haveI : SecondCountableTopology D := TopologicalSpace.secondCountableTopology_induced _ _ J
  have hJ : Continuous J := continuous_induced_dom
  have hv : Continuous (fun d : D => d.val) := by
    rw [continuous_iff_continuousAt]
    intro f
    rw [ContinuousAt,(schwartz_withSeminorms ℂ X ℂ).tendsto_nhds]
    rintro ⟨i,j⟩ ε hε
    have hc : Continuous fun d : D => (n:ℝ)^i * dist (J d j) (J f j) :=
      continuous_const.mul (((continuous_apply j).comp hJ).dist continuous_const)
    have ht := hc.continuousAt (x:=f) |>.eventually
      (gt_mem_nhds (show (n:ℝ)^i * dist (J f j) (J f j) < ε by simpa using hε))
    filter_upwards [ht] with d hd
    refine lt_of_le_of_lt ?_ hd
    change jet i j (d.val - f.val) ≤ _
    refine SchwartzMap.seminorm_le_bound ℂ i j _ (by positivity) fun x => ?_
    have hs : iteratedFDeriv ℝ j (d.val-f.val) x =
        iteratedFDeriv ℝ j d.val x - iteratedFDeriv ℝ j f.val x :=
      iteratedFDeriv_sub_apply (d.val.smooth _).contDiffAt (f.val.smooth _).contDiffAt
    rw [hs]
    by_cases hx : x ∈ K
    · have hn : ‖x‖ ≤ n := mem_closedBall_zero_iff.mp hx
      rw [← dist_eq_norm]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hn _)
        (ContinuousMap.dist_apply_le_dist (f:=J d j) (g:=J f j) ⟨x,hx⟩)
        dist_nonneg (by positivity)
    · have hz (g : D) : iteratedFDeriv ℝ j g.val x = 0 := by
        by_contra h
        exact hx (g.property (support_iteratedFDeriv_subset (𝕜:=ℝ) j
          (Function.mem_support.mpr h)))
      rw [hz d,hz f,sub_self,norm_zero,mul_zero]
      positivity
  obtain ⟨R,hR,hr⟩ := TopologicalSpace.exists_countable_dense D
  refine ⟨Subtype.val '' R,?_,hR.image _,?_⟩
  · rintro _ ⟨x,_,rfl⟩
    exact x.property
  intro f hf
  exact image_closure_subset_closure_image hv ⟨⟨f,hf⟩,hr _,rfl⟩

/-- Chosen once in the fixed test space, outside the sector quantifier. -/
structure TestFamily where
  atRadius : ℕ → Set Test
  inside : ∀ n, atRadius n ⊆ supported n
  small : ∀ n, (atRadius n).Countable
  dense : ∀ n, supported n ⊆ closure (atRadius n)

theorem test_family_exists : Nonempty TestFamily := by
  choose E he hc hd using separable_ball
  exact ⟨E,he,hc,hd⟩

namespace TestFamily
variable (B : TestFamily)

def letters := ⋃ n, B.atRadius n

lemma countable_letters : B.letters.Countable := Set.countable_iUnion B.small

lemma dense_letters : Dense B.letters := by
  intro f
  apply isClosed_closure.mem_of_tendsto (cut_tendsto f)
  refine Eventually.of_forall fun i => ?_
  have hc : HasCompactSupport (⇑(cut i f)) :=
    (isCompact_closedBall (0:X) _).of_isClosed_subset (isClosed_tsupport _) (cut_support i f)
  obtain ⟨n,hn⟩ := supported.exists hc
  exact closure_mono (subset_iUnion B.atRadius n) (B.dense n hn)

abbrev Code := List (Paper.Field × ↥B.letters)
instance : Countable B.Code := by
  letI := B.countable_letters.to_subtype
  unfold Code
  infer_instance

def decode (w : B.Code) : Word := w.map fun e => (e.1,e.2.val)

lemma compact (w : B.Code) : CompactWord (B.decode w) := by
  intro e he
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp he
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp d.2.property
  exact supported.compact (B.inside n hn)

/-- Vary just one letter at a time. This avoids a joint continuity
assumption for a product of unbounded operators. -/
lemma extend_word (P : Word → Prop)
    (hc : ∀ (a b : Word) (l : Paper.Field), IsClosed {f : Test | P (a ++ (l,f)::b)})
    (h : ∀ w, P (B.decode w)) (w : Word) : P w := by
  suffices hs : ∀ b, ∀ a : B.Code, P (B.decode a ++ b) from hs w []
  intro b
  induction b with
  | nil => simpa only [List.append_nil] using h
  | cons e b ih =>
    intro a
    rcases e with ⟨l,f⟩
    apply closure_minimal _ (hc (B.decode a) b l) (B.dense_letters f)
    intro g hg
    have he := ih (a ++ [(l,⟨g,hg⟩)])
    unfold decode at he
    erw [List.map_append,List.append_assoc] at he
    exact he

end TestFamily
end ChargeLimit.Physical
