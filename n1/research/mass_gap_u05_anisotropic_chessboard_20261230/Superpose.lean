import StripBound.Position
import MassLift.Assemble

/-! Linearity for a sum of tests with a common time support. There is no ordering requirement between summands. -/
noncomputable section
namespace StripBound
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag LatticeDag.BoundsSplit
open scoped ComplexConjugate
open LatticeDag.FieldNodes
variable {o : Ops} {G : Points} {S : Schwinger}
variable {u v w z : Word} {p q : Mark} {f g : Test} {U V W : Label}
variable {a b t s δ ℓ ε : ℝ} {x y : E4} {j k m n : ℕ}
variable {θ : Fin 4 → Label → Label}
open MeasureTheory Function
variable {ι : Type*} {I : Finset ι} {y₀ : ι → Test} {c₀ : ι → ℂ}
theorem insert_factor (F : Fin k → Test) (i : Fin k) (f : Test) (x : Fin k → E4) :
    (∏ j, update F i f j (x j)) =
      f (x i) * ∏ j ∈ Finset.univ \ {i}, F j (x j) := by
  have a : (fun j => update F i f j (x j)) = update (fun j => F j (x j)) i (f (x i)) := by
    funext j
    by_cases e : j = i
    · subst j; simp
    simp only [update_of_ne e]
  exact (congrArg (fun g => ∏ j, g j) a).trans
    (Finset.prod_update_of_mem (Finset.mem_univ i) _ _)

theorem point_superpose (q : PointClauses S G o) (V : Fin k → Label)
    (F : Fin k → Test) (i : Fin k) (e : f = ∑ a ∈ I, c₀ a • y₀ a)
    (h : TimeOrdered (update F i f)) (t : ∀ a ∈ I, TimeOrdered (update F i (y₀ a))) :
    S k V (update F i f) = ∑ a ∈ I, c₀ a * S k V (update F i (y₀ a)) := by
  let g (a : ι) (x : Fin k → E4) := c₀ a *
    (G k x V * ∏ j, update F i (y₀ a) j (x j))
  have r : ∀ a ∈ I, Integrable (g a) :=
    fun a ha => (kernel_integrable q V (t a ha)).const_mul _
  have z : ∀ a ∈ I, c₀ a * S k V (update F i (y₀ a)) = ∫ x, g a x := by
    intro a ha
    rw [q.kernel _ _ _ (t a ha)]
    exact (integral_const_mul _ _).symm
  rw [Finset.sum_congr rfl z,← integral_finset_sum I r,q.kernel _ _ _ h]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [g,insert_factor]
  rw [e,MassLift.apply_sum,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [SchwartzMap.smul_apply,smul_eq_mul]
  ring

theorem slot_superpose (q : PointClauses S G o) (e : f = ∑ a ∈ I, c₀ a • y₀ a)
    (h : Ordered (u ++ (V,f) :: v)) (t : ∀ a ∈ I, Ordered (u ++ (V,y₀ a) :: v)) :
    val S (u ++ (V,f) :: v) = ∑ a ∈ I, c₀ a * val S (u ++ (V,y₀ a) :: v) := by
  obtain ⟨k,i,L,F,m⟩ := slot u v
  simp only [← m,order_iff] at h t
  simp only [← m,BoundsSplit.word,val_ofFn]
  exact point_superpose q _ F i e h t

#print axioms StripBound.insert_factor
#print axioms StripBound.point_superpose
#print axioms StripBound.slot_superpose

end StripBound
end
