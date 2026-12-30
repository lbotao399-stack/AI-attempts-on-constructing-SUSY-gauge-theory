import SeaGeometry.Steps

/-! A cut must preserve the ordered product as a function of all original links, the seam sign and the multiplicity of each link. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaGeometry

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
variable {n : ℕ} [NeZero n]
variable {x y z u v : Site n}

structure Same (p q : Walk x y) : Prop where
  size : steps p = steps q
  count : ∀ l, hits l p = hits l q
  seam : boundary p = boundary q
  product : ∀ U, readPath U p = readPath U q

theorem cut_left (p : Walk x y) : Same p (.join (.idle x) p) := by
  constructor <;> intros <;> simp [steps,hits,boundary,readPath]

theorem cut_right (p : Walk x y) : Same p (.join p (.idle y)) := by
  constructor <;> intros <;> simp [steps,hits,boundary,readPath]

theorem cut_reverse {p : Walk x y} {a : Walk x u} {b : Walk u y}
    (h : Same p (.join a b)) : Same (.rev p) (.join (.rev b) (.rev a)) := by
  constructor
  · rw [steps,h.size,steps,steps,steps,steps,add_comm]
  · intro l
    simp only [hits,h.count,add_comm]
  · simp only [boundary,h.seam,mul_comm]
  · intro U
    simp only [readPath,h.product,mul_inv_rev]

theorem cut_before {p : Walk x y} {a : Walk x u} {b : Walk u y}
    (h : Same p (.join a b)) (q : Walk y z) :
    Same (.join p q) (.join a (.join b q)) := by
  constructor <;> intros <;>
    simp only [steps,hits,boundary,readPath,h.size,h.count,h.seam,h.product,add_assoc,mul_assoc]

theorem cut_after (p : Walk x y) {q : Walk y z} {a : Walk y u} {b : Walk u z}
    (h : Same q (.join a b)) : Same (.join p q) (.join (.join p a) b) := by
  constructor <;> intros <;>
    simp only [steps,hits,boundary,readPath,h.size,h.count,h.seam,h.product,add_assoc,mul_assoc]

theorem cut_concat {p : Walk x y} {a : Walk x u} {b : Walk u y}
    {c : Walk u v} {d : Walk v y} (h : Same p (.join a b)) (k : Same b (.join c d)) :
    Same p (.join a (.join c d)) := by
  constructor <;> intros <;>
    simp only [steps,hits,boundary,readPath,h.size,h.count,h.seam,h.product,
      k.size,k.count,k.seam,k.product]

#print axioms XuGap.SeaGeometry.Same
#print axioms XuGap.SeaGeometry.cut_left
#print axioms XuGap.SeaGeometry.cut_right
#print axioms XuGap.SeaGeometry.cut_reverse
#print axioms XuGap.SeaGeometry.cut_before
#print axioms XuGap.SeaGeometry.cut_after
#print axioms XuGap.SeaGeometry.cut_concat

end XuGap.SeaGeometry
