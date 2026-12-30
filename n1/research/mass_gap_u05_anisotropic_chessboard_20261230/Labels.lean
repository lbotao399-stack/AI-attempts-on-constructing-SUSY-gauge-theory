import StripBound.Position

/-! Only separated, strictly ordered smears are used for linearity and null labels. -/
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
theorem point_linear (c : PointClauses S G o) (V : Fin k → Label)
    {F : Fin k → Test} (hf : TimeOrdered F) (j : Fin k) :
    IsLinearMap ℂ (fun W => S k (update V j W) F) := by
  constructor
  · intro a b
    simp only [c.kernel _ _ _ hf,MultilinearMap.map_update_add,add_mul]
    exact integral_add (kernel_integrable c _ hf) (kernel_integrable c _ hf)
  · intro a b
    simp only [c.kernel _ _ _ hf,MultilinearMap.map_update_smul,smul_eq_mul,mul_assoc]
    exact integral_const_mul _ _

theorem point_null (c : PointClauses S G o) (V : Fin k → Label)
    {F : Fin k → Test} (hf : TimeOrdered F) (j : Fin k) (h : W ∈ null G) :
    S k (update V j W) F = 0 := by
  rw [c.kernel _ _ _ hf]
  have z : ∀ x : Fin k → E4, G k x (update V j W) * ∏ i, F i (x i) = 0 := by
    intro x
    by_cases e : (∏ i, F i (x i)) = 0
    · exact mul_eq_zero_of_right _ e
    rw [h k j V x (ordered_inj hf e),zero_mul]
  simp only [z,integral_zero]

theorem slot_linear (c : PointClauses S G o) (h : Ordered (u ++ (V,f) :: v)) :
    IsLinearMap ℂ (fun W => val S (u ++ (W,f) :: v)) := by
  obtain ⟨k,j,L,F,e⟩ := slot u v
  rw [← e,order_iff] at h
  simp only [← e,BoundsSplit.word,val_ofFn]
  exact point_linear c L h j

theorem slot_null (c : PointClauses S G o) (h : Ordered (u ++ (V,f) :: v))
    (e : V - W ∈ null G) : val S (u ++ (V,f) :: v) = val S (u ++ (W,f) :: v) := by
  have l := slot_linear c h
  have z : val S (u ++ (V-W,f) :: v) = 0 := by
    obtain ⟨k,j,L,F,g⟩ := slot u v
    rw [← g,order_iff] at h
    rw [← g,BoundsSplit.word,val_ofFn]
    exact point_null c L h j e
  have t := l.map_add (V-W) W
  rw [sub_add_cancel,z,zero_add] at t
  exact t

#print axioms StripBound.point_linear
#print axioms StripBound.point_null
#print axioms StripBound.slot_linear
#print axioms StripBound.slot_null

end StripBound
end
