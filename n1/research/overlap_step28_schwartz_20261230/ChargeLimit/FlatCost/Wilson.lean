import ChargeLimit.FlatCost.Sparse
import ChargeLimit.FlatCost.Insert
import ChargeLimit.TailCliff

/-! Spin assembly for either a general regular field or a complex perturbation from the identity. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.FlatCost

open Matrix
open Propagator (Free Clean green flat)
open Schatten (hs)
open scoped NNReal
variable {N : ℕ+} {cut : Paper.Lattice N} {A B C D E F X Y : FieldOp N}
  {a b c d : ℝ} {r : ℝ≥0}
open ComplexLink (Small place shift mark mark_norm Color spin)
open Relative (core)
open Force (chord)
variable {V : GaugeField N} {i : Fin 4} {W : Paper.Lattice N → Color}
  {u : Paper.Lattice N → ℝ}

variable {s : ℝ}

lemma negate {E : FieldOp N} (h : Budget cut r E s) : Budget cut r (-E) s := by
  simpa using h.real (-1)

lemma average {E F : FieldOp N} (h : Budget cut r E s) (k : Budget cut r F s) :
    Budget cut r ((1/2:ℝ) • (E+F)) s :=
  ((h.add k).real (1/2:ℝ)).mono (by rw [abs_of_pos (by norm_num)]; linarith)

lemma unit_spin {E : FieldOp N} (h : Budget cut r E s) (S : Dispersion.Spin)
    (hs : onSpin S ∈ unitary (FieldOp N)) : Budget cut r (onSpin S * E) s := by
  have he := h.left (Propagator.spin_free cut S)
  rwa [CStarRing.norm_of_mem_unitary hs,one_mul] at he

lemma both {E F : FieldOp N} (h : Budget cut r E s) (k : Budget cut r F s) (i : Fin 4) :
    Budget cut r (spin i E F) (2*s) := by
  rw [spin,sub_eq_add_neg,two_mul]
  exact (negate (average h k)).add
    (unit_spin (average h (negate k)) _ (Tail.gamma_unit N i))

lemma axes {f : Fin 4 → FieldOp N} (h : ∀ i, Budget cut r (f i) s) :
    Budget cut r (∑ i, f i) (4*s) := by
  rw [Fin.sum_univ_four]
  exact ((((h 0).add (h 1)).add (h 2)).add (h 3)).mono (le_of_eq (by ring))

def scaled (r : ℝ≥0) : ℝ≥0 := 5000000 * r

lemma reprice (h : Budget cut r E 4800) :
    Budget cut (scaled r) E (1/1024) := by
  have he : ((scaled r):ℝ) = 5000000 * (r:ℝ) := by simp [scaled]
  have hu : (r:ℝ)*4800 ≤ (scaled r : ℝ)*(1/1024) := by rw [he]; linarith only [r.property]
  refine ⟨by norm_num,h.size.trans hu,h.relative.trans hu,?_⟩
  intro X Y hx hy
  refine (h.test X Y hx hy).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [he]
  linarith only [sq_nonneg (r:ℝ)]

theorem assemble {f b : Fin 4 → FieldOp N}
    (h : ∀ i, Budget cut r (f i) 600 ∧ Budget cut r (b i) 600) :
    Budget cut (scaled r) (onSpin gammaFive * ∑ i, spin i (f i) (b i)) (1/1024) := by
  apply reprice
  refine unit_spin ?_ _ (Tail.chir_unit N)
  have ht := axes (fun i => both (h i).1 (h i).2 i)
  exact ht.mono (by norm_num)

end ChargeLimit.FlatCost
