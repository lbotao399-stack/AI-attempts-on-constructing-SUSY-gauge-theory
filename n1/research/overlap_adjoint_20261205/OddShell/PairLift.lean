import OddShell.LinePolynomial
import OddShell.SpinWords

/-! Continue a real one-parameter family of field actions by its finite spin expansion. Linearity follows from uniqueness. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 1800000
set_option maxRecDepth 5400

variable {G V : Type} [AddCommGroup V] [Module ℂ V]
    (M N : ℂ → Module.End ℂ WeylPair)
    (m : ∀ u i, linePolynomial (fun z => M z u i))
    (n : ∀ u i, linePolynomial (fun z => N z u i))

def lineSpinWord (z : ℂ) (w : List SpinEntry) : ℂ :=
  (w.map fun i => (if i.1 then N z else M z) (spinUnit i.2.1) i.2.2).prod

include m n in
theorem lineSpinWord_poly (w : List SpinEntry) :
    linePolynomial (fun z => lineSpinWord M N z w) := by
  induction w with
  | nil => exact linePolynomial.constant 1
  | cons i w ih =>
    have hi : linePolynomial (fun z =>
        (if i.1 then N z else M z) (spinUnit i.2.1) i.2.2) := by
      cases h : i.1
      · exact m _ _
      · exact n _ _
    exact hi.mul ih

variable (B : G → Module.End ℂ WeylPair) (A : G → Module.End ℂ V)
    (e : ∀ v, (fun g => A g v) ∈ spinWordSums B V)
    (r : ℝ → G) (hr : ∀ t : ℝ, B (r t) = M t)
    (hd : ∀ t : ℝ, dottedMap (B (r t)) = N t)

include hr hd in
theorem lineSpinWord_at (w : List SpinEntry) (t : ℝ) :
    lineSpinWord M N t w = spinMonomial (B (r t)) w := by
  unfold lineSpinWord spinMonomial spinEntry
  simp only [← hd,← hr]
  congr 2
  funext i
  cases h : i.1 <;> simp

include m n e hr hd in
theorem pair_polynomial_extension (v : V) :
    ∃ f : ℂ → V, fieldPolynomial f ∧ ∀ t : ℝ, f t = A (r t) v := by
  obtain ⟨j,w,a,h⟩ := e v
  refine ⟨fun z => ∑ i, lineSpinWord M N z (w i) • a i,?_,?_⟩
  · intro k
    simp only [map_sum,map_smul,smul_eq_mul]
    exact linePolynomial.sum Finset.univ
      (fun i z => lineSpinWord M N z (w i) * k (a i))
      (fun i => (lineSpinWord_poly M N m n (w i)).mul (linePolynomial.constant _))
  intro t
  simp only [lineSpinWord_at M N B r hr hd]
  exact (h (r t)).symm

include m n e hr hd in
theorem pair_polynomial_lift :
    ∃ T : ℂ → Module.End ℂ V,
      (∀ v, fieldPolynomial fun z => T z v) ∧ ∀ t : ℝ, T t = A (r t) := by
  choose f hf ha using pair_polynomial_extension M N m n B A e r hr hd
  let T (z : ℂ) : Module.End ℂ V := {
    toFun := fun v => f v z
    map_add' := fun x y => (hf (x+y)).real_ext ((hf x).add (hf y))
      (fun t => by simp only [ha,map_add]) z
    map_smul' := fun c x => (hf (c • x)).real_ext ((hf x).scale (linePolynomial.constant c))
      (fun t => by simp only [ha,map_smul]) z }
  exact ⟨T,hf,fun t => LinearMap.ext (fun v => ha v t)⟩

#print axioms XuGap.NativeSchwartz.lineSpinWord
#print axioms XuGap.NativeSchwartz.lineSpinWord_poly
#print axioms XuGap.NativeSchwartz.lineSpinWord_at
#print axioms XuGap.NativeSchwartz.pair_polynomial_extension
#print axioms XuGap.NativeSchwartz.pair_polynomial_lift
end XuGap.NativeSchwartz
