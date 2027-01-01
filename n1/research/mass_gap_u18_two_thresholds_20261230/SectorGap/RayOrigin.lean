import SectorGap.Two
import SectorGap.RayRate
import SectorGap.ProbeRadii

/-!
# A single time-axis profile

At each positive distance one measures the full normalized matrix
with its first insertion at the origin. The common scale is r.
The second scale used in the four running limits is r squared.
-/

noncomputable section
open scoped Topology
open Filter MeasureTheory GoT LatticeGap

namespace SectorGap.AxisTest

open Point LatticeDag.FieldNodes

def kernel (G : Points) (V : Fin 6 → Label) (a b : Fin 6) (d : ℝ) :=
  G 2 (axis 0 d) ![V a,V b]

def Trace (G : Points) (V : Fin 6 → Label) (L : Six) : Prop :=
  ∀ a b, Tendsto (fun d => weight d a b * kernel G V a b d) (𝓝[>] 0) (𝓝 (L a b))

def big (q : ℕ) := Probe.radius (q+1)
def tiny (q : ℕ) := big q ^ 2

theorem big_small (q : ℕ) : 0 < big q ∧ big q < 1 :=
  ⟨Probe.positive _,Real.exp_lt_one_iff.mpr (by push_cast; linarith)⟩

theorem tiny_small (q : ℕ) : 0 < tiny q ∧ tiny q < 1 :=
  ⟨pow_pos (big_small q).1 _,pow_lt_one₀ (big_small q).1.le (big_small q).2 two_ne_zero⟩

theorem big_limit : Tendsto big atTop (𝓝[>] 0) :=
  (tendsto_add_atTop_iff_nat 1).mpr Probe.towards

theorem tiny_limit : Tendsto tiny atTop (𝓝[>] 0) := by
  have t := tendsto_nhdsWithin_iff.mp big_limit
  exact tendsto_nhdsWithin_iff.mpr ⟨by simpa using t.1.pow 2,Eventually.of_forall fun q => (tiny_small q).1⟩

theorem log_ratio (q : ℕ) :
    Real.log (1/big q) / Real.log (1/tiny q) = 1/2 := by
  have n : Real.log (big q) ≠ 0 := (Real.log_neg (big_small q).1 (big_small q).2).ne
  rw [tiny,one_div,one_div,Real.log_inv,Real.log_inv,Real.log_pow]
  push_cast
  field_simp
  ring

def fixed {V : Fin 6 → Label} {L : Six} (h : valid V L) : Scales where
  V := V
  dim := h.1
  r := big
  s := tiny
  small_r := big_small
  small_s := tiny_small
  shrink := tendsto_nhdsWithin_iff.mp big_limit |>.1
  smaller := tendsto_nhdsWithin_iff.mp tiny_limit |>.1
  ratio := by simp only [log_ratio]; exact tendsto_const_nhds
  L := L
  det := h.2.1
  block := h.2.2

theorem independent {G : Points} (tr : TranslationClause G) {u v : ℝ} (lt : u < v)
    (V : Fin 2 → Label) :
    G 2 (axis u v) V = G 2 (axis 0 (v-u)) V := by
  have inj : Function.Injective (axis u v) := by
    intro i j h
    rcases lt_trichotomy i j with e|e|e
    · exact ((axis_order lt i j e).ne (congrArg (fun x : E4 => x 0) h)).elim
    · exact e
    · exact ((axis_order lt j i e).ne (congrArg (fun x : E4 => x 0) h.symm)).elim
  have shift : (fun j => axis u v j + -timePoint u) = axis 0 (v-u) := by
    funext j
    fin_cases j
    · change timePoint u + -timePoint u = timePoint 0
      rw [add_neg_cancel]
      ext i
      simp [timePoint,EuclideanSpace.single_apply]
    · change timePoint v + -timePoint u = timePoint (v-u)
      ext i
      by_cases h : i = 0 <;> simp [h,timePoint,EuclideanSpace.single_apply,sub_eq_add_neg]
  rw [← shift]
  exact (tr _ _ _ _ inj).symm

end SectorGap.AxisTest

#print axioms SectorGap.AxisTest.big_small
#print axioms SectorGap.AxisTest.tiny_small
#print axioms SectorGap.AxisTest.big_limit
#print axioms SectorGap.AxisTest.tiny_limit
#print axioms SectorGap.AxisTest.log_ratio
#print axioms SectorGap.AxisTest.independent
