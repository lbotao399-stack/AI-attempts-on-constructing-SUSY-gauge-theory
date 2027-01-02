import Su2Spatial.BoundPair
import Mathlib.Analysis.Normed.Group.Tannery

/-! Take a limit of the actual smeared insertions. The bound is independent of all integer translates, of both box sizes, and of how the translates wind. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 700000
set_option maxRecDepth 4000

open Torus
variable {b d k : ℕ} {c a : BoxScalar} {P Q : BoxTest}
variable {r : ℕ → FixedRegulator} {m : ℝ}

theorem time_series_limit {J : Type} {L : Filter J} [L.NeBot]
    {s : J → FixedRegulator} {F : Fin k → BoxTest} {h : (Fin k → ℤ) → ℂ}
    (hm : 0 < m) (hu : m ≤ 1) (hf : ∀ i r, finiteTest r m (F i r))
    {B : Fin k → ℝ} (hb : ∀ᶠ j in L, ∀ i, testNorm (s j) m (F i (s j)) ≤ B i)
    {w : (Fin k → ℤ) → ℂ}
    (hw : ∀ t, Tendsto (fun j => testIntegral (s j) m (timeWord (s j)
        (fun i => F i (s j)) t) Set.univ) L (𝓝 (w t)))
    (hh : Summable (fun t => ‖h t‖)) :
    HasSum (fun t => h t * w t) (∑' t, h t * w t) ∧
      ‖∑' t, h t * w t‖ ≤ (∑' t, ‖h t‖) * ∏ i, B i ∧
      Tendsto (fun j => testIntegral (s j) m (smearTime (s j)
        (fun i => F i (s j)) h) Set.univ) L (𝓝 (∑' t, h t * w t)) := by
  let y := fun j t => h t * testIntegral (s j) m (timeWord (s j) (fun i => F i (s j)) t) Set.univ
  have hy : ∀ t, Tendsto (fun j => y j t) L (𝓝 (h t * w t)) := fun t => (hw t).const_mul _
  have hz : ∀ᶠ j in L, ∀ t, ‖y j t‖ ≤ ‖h t‖ * ∏ i, B i := by
    filter_upwards [hb] with j hj
    intro t
    obtain ⟨hf',hb'⟩ := time_word_bound _ t (fun i => hf i (s j))
    dsimp only [y]
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact ((test_total hm hu le_rfl Set.univ hf').2.2.trans hb').trans
      (Finset.prod_le_prod (fun _ _ => test_nonneg _ _ _) (fun i _ => hj i))
  have hi := hh.mul_right (∏ i, B i)
  have hg : ∀ t, ‖h t * w t‖ ≤ ‖h t‖ * ∏ i, B i :=
    fun t => le_of_tendsto (hy t).norm (hz.mono fun _ a => a t)
  have hs := Summable.of_norm_bounded _ hi hg
  refine ⟨hs.hasSum,?_,(tendsto_tsum_of_dominated_convergence hi hy hz).congr ?_⟩
  · simpa only [tsum_mul_right] using (norm_tsum_le_tsum_norm hs.norm).trans (hs.norm.tsum_le_tsum hg hi)
  intro j
  exact (smear_read m _ (fun i => hf i (s j)) hh).tsum_eq

theorem series_lift {I : Type} {x : I → ℂ} {y : ℕ → ℂ} {C : ℝ}
    (h : HasSum x (∑' i, x i) ∧ ‖∑' i, x i‖ ≤ C ∧
      Tendsto y atTop (𝓝 (∑' i, x i))) :
    HasSum x (limUnder atTop y) ∧ ‖limUnder atTop y‖ ≤ C ∧
      Tendsto y atTop (𝓝 (limUnder atTop y)) := by
  rw [h.2.2.limUnder_eq]
  exact h

set_option maxHeartbeats 130000 in
theorem commonWords.smear (hr : commonWords r m) (hm : 0 < m) (hu : m ≤ 1)
    (ht : ∀ j i, (r j).geometry.n.time = (r i).geometry.n.time)
    (hs : Tendsto (fun j => (r j).geometry.n.space) atTop atTop) {F : Fin k → BoxTest}
    (hf : ∀ i, localTest b (F i)) :
    ∃ B : Fin k → ℝ, (∀ i, 0 ≤ B i) ∧
      ∀ h : (Fin k → ℤ) → ℂ, Summable (fun t => ‖h t‖) →
        let P : BoxTest := fun s => smearTime s (fun i => F i s) h
        HasSum (fun t => h t * spatialRead r m (fun s => timeWord s (fun i => F i s) t))
          (spatialRead r m P) ∧
        ‖spatialRead r m P‖ ≤ (∑' t, ‖h t‖) * ∏ i, B i ∧
        Tendsto (fun j => testIntegral (r j) m (P (r j)) Set.univ)
          atTop (𝓝 (spatialRead r m P)) := by
  choose B hB hb using fun i => (hf i).uniform m ht hs
  refine ⟨B,hB,?_⟩
  intro h hh P
  apply series_lift (y:=fun j => testIntegral (r j) m (P (r j)) Set.univ)
  apply time_series_limit (J:=ℕ) (k:=k) (s:=r) (L:=atTop) (F:=F) (h:=h) (B:=B)
    (w:=fun t => spatialRead r m (fun s => timeWord s (fun i => F i s) t)) hm hu
  · exact fun i s => (hf i).finite s m
  · exact .of_forall fun j i => hb i j
  · intro t
    exact hr.converges (P:=fun s => timeWord s (fun i => F i s) t) (localTest.times F t hf)
  · exact hh

end Thermal.Su2Construction
end
