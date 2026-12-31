import SparseRunning.Raw
import SparseRunning.OrderedLimits

/-! Apply the original limit to each fixed scale. Both fields are on the same selected A torus. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeDag LatticeDag.Flow
open scoped SchwartzMap
open GoT GoT.Theory LatticeGap LatticeDag.BoundsSplit LatticeDag.FieldNodes LatticeDag.Decay LatticeDag.Charges
namespace SparseRunning

variable {tr : Trajectory} {R : Renormalization tr}

def sample (s : Selection R) (V Vb : Label) (f g : Test) (h : ℝ) (m i N : ℕ) : ℂ :=
  observe (fun _ => R.corr (s.p i) (s.c N)) V Vb f g h m

theorem successive (s : Selection R) (V Vb : Label) {f g : Test}
    (o : TimeOrdered ![f,g]) (h : ℝ) :
    Successive (sample s V Vb f g h) (observe s.S V Vb f g h) := by
  obtain ⟨box,b⟩ := s.limit
  intro m
  let r := radius h m
  obtain ⟨inner,outer⟩ := b 2 ![V,Vb] ![dilate r f,dilate r g] (timeOrdered_dilate o (radius_pos h m))
  refine ⟨fun i => observe (box i) V Vb f g h m,?_,outer.const_mul ((r:ℂ)^2)⁻¹⟩
  filter_upwards [inner] with i hi
  exact hi.const_mul ((r:ℂ)^2)⁻¹

def normalizer (s : Selection R) (h : ℝ) (m i N : ℕ) : ℝ :=
  scale tr h m (s.p i) (s.c N)

def determinant (s : Selection R) (z : Shift) (V Vb : Label) (f g : Test)
    (h : ℝ) (m i N : ℕ) : ℂ :=
  detPair R z V Vb (dilate (radius h m) f) (dilate (radius h m) g) (s.p i) (s.c N)

theorem compare (s : Selection R) (z : Shift) (V Vb : Label) (f g : Test)
    (h : ℝ) (m i N : ℕ) :
    ‖determinant s z V Vb f g h m i N‖ = ‖sample s V Vb f g h m i N‖ * normalizer s h m i N :=
  priced R z V Vb f g h m (s.p i) (s.c N)

end SparseRunning

#print axioms SparseRunning.successive
#print axioms SparseRunning.compare
