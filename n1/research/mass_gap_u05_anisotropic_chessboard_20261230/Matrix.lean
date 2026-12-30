import StripBound.Superpose
import StripBound.Central

/-! Keep the insertion between the same states while varying the label or summing the tests. -/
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
variable {F K : Packet}
structure Near (ε : ℝ) (f : Test) : Prop where
  pos : 0 < ε
  compact : HasCompactSupport f
  time : ∀ x ∈ tsupport f, |x 0| ≤ ε/2

theorem Near.shrink (a : Near ε f) (h : tsupport g ⊆ tsupport f) : Near ε g :=
  ⟨a.pos,a.compact.of_isClosed_subset (isClosed_tsupport _) h,fun x hx => a.time x (h hx)⟩

theorem Near.fit (a : Near ε f) (V : Label) : Fits ε (V,f) := by
  refine ⟨a.pos,a.compact,fun x hx => ?_⟩
  have z := abs_le.mp (a.time x hx)
  constructor <;> linarith [a.pos]

theorem Near.ordered (a : Near ε f) (V : Label) (hu : Positive u) (hv : Positive v) (o : Ops) :
    Ordered (bra o (slide 0 ε u) ++ (V,f) :: slide 0 ε v) := by
  have z := slide_order (bridge_order hu (advance_positive (a.fit V) hv) o) (-ε)
  rw [advance,slide_append,slide_append,slide_twice,slide_twice,
    neg_add_cancel,slide_zero,show -ε+2*ε = ε by ring,← bra_time,List.singleton_append] at z
  exact z

theorem through_labels (q : PointClauses S G o) (h : Near ε f) (F K : Packet) :
    IsLinearMap ℂ (fun V => through S o F K ε (V,f)) := by
  have a (i j) : IsLinearMap ℂ (fun V => middle S o ε (V,f) (F.words i) (K.words j)) :=
    slot_linear q (h.ordered 0 (F.pos i) (K.pos j) o)
  constructor
  · intro U V
    simp only [through,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [(a i j).map_add U V,mul_add]
  · intro z V
    simp only [through,smul_eq_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [(a i j).map_smul z V,smul_eq_mul]
    ring

theorem through_sum (q : PointClauses S G o) (e : f = ∑ a ∈ I, c₀ a • y₀ a)
    (h : Near ε f) (t : ∀ i ∈ I, Near ε (y₀ i)) (V : Label) (F K : Packet) :
    through S o F K ε (V,f) =
      ∑ a ∈ I, c₀ a * through S o F K ε (V,y₀ a) := by
  simp only [through,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have z := slot_superpose q e (h.ordered V (F.pos i) (K.pos j) o)
    (fun a ha => (t _ ha).ordered V (F.pos i) (K.pos j) o)
  rw [middle,z,Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => mul_left_comm _ _ _

#print axioms StripBound.Near
#print axioms StripBound.Near.shrink
#print axioms StripBound.Near.fit
#print axioms StripBound.Near.ordered
#print axioms StripBound.through_labels
#print axioms StripBound.through_sum

end StripBound
end
