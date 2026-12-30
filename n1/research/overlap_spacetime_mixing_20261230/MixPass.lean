import MixNorm
import MixLinear
import MixApprox
import CoreSequence
import CoreDense

/-!
# Control interpolation errors independently of the spacetime translate
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
namespace SpacetimeMixing
variable {T : Theory} {ι : Type} {F : Filter ι} {X : ι → E4}

open OddLocal LocalCore

theorem approximate (s : SYM T) (l : List (T.L × Test)) (v w : T.U.smooth)
    (h : ∀ z ∈ T.localVectors, Cluster T (word T l) z w F X) :
    Cluster T (word T l) v w F X := by
  obtain ⟨n,C,_,r⟩ := uniform_bound s l
  obtain ⟨u,d,e⟩ := energy_sequence (T := T) ⟨s.vacuum_trans,s.field_trans⟩ (total_of_sym s) v
  have z : Tendsto (fun j => (u j : T.H)) atTop (𝓝 (v : T.H)) := by
    have j : Tendsto (fun i => ‖((v-u i : T.U.smooth) : T.H)‖) atTop (𝓝 0) := by
      simpa only [PoincareRep.energy,pow_zero,Module.End.one_apply] using e 0
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [Submodule.coe_sub] at j
    simpa only [norm_sub_rev (v : T.H)] using j
  have t : Tendsto (fun j => ‖(w : T.H)‖ * (C * p T n (v-u j))) atTop (𝓝 0) := by
    simpa only [p,mul_zero] using ((e n).const_mul C).const_mul ‖(w : T.H)‖
  unfold Cluster at *
  apply approximation (fun j => h _ (d j)) _ t
  · intro j i
    change ‖⟪(w : T.H),(shifted T (word T l) (X i) v : T.H)⟫_ℂ -
      ⟪(w : T.H),(shifted T (word T l) (X i) (u j) : T.H)⟫_ℂ‖ ≤ _
    rw [← inner_sub_right,← Submodule.coe_sub,← shifted_sub]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (r _ _) (norm_nonneg _))
  · exact (tendsto_const_nhds.inner z).const_mul _

#print axioms SpacetimeMixing.approximate
end SpacetimeMixing
