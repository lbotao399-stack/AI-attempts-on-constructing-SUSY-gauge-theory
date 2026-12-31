import TimeForms.Seam

/-! The Euclidean time line and its action on smeared words. -/
noncomputable section
namespace TimeForms
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory GoT LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact
open LatticeDag.Exchange PairedWords BoundaryWords LatticeMove
variable {tr : Trajectory} {i N k l : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}
variable {V : Label} {w : Word}
open LatticeDag.Symmetry LatticeDag.OneMap
variable {R : Renormalization tr} {y : ℕ → ℕ → Label → Test → ℂ}
variable {u v : Word} {p c : ℕ → ℕ} {B : ℕ → Schwinger} {S : Schwinger}
variable {G : Set Label}
open MassBridge
variable {o : FieldNodes.Ops} {P : FieldNodes.Points}

def along (t : ℝ) : E4 := t • FieldNodes.e0

theorem along_apply (t : ℝ) (μ : Fin 4) : along t μ = if μ = 0 then t else 0 := by
  rw [along, FieldNodes.e0, PiLp.smul_apply, EuclideanSpace.single_apply, smul_eq_mul]
  by_cases e : μ = 0 <;> simp [e,Ne.symm]

theorem along_time (t : ℝ) : along t 0 = t := by simp [along_apply]

theorem along_flip (t : ℝ) : BoundsSplit.flip 0 (along t) = along (-t) := by
  ext μ
  rw [flip_apply, along_apply, along_apply]
  split <;> simp

theorem vec_ray (tr : Trajectory) (N : ℕ) (d : ℤ) :
    latticeVec tr N (ray d) = along (tr.a N * d) := by
  ext μ
  rw [along_apply,vec_apply]
  have h : μ-1 = 3 ↔ μ = 0 := by fin_cases μ <;> decide
  simp [ray,h]

def pushed (t : ℝ) (w : Word) := stepWord (along t) w

theorem pushed_zero (w : Word) : pushed 0 w = w := by
  have h : shiftM (along 0) = id := by
    funext p
    refine Prod.ext rfl ?_
    ext x
    change p.2 (x - along 0) = p.2 x
    simp [along]
  rw [pushed,stepWord,h,List.map_id]

theorem pushed_append (s : ℝ) (u v : Word) :
    pushed s (u ++ v) = pushed s u ++ pushed s v := List.map_append

theorem pushed_add (s t : ℝ) (w : Word) :
    pushed s (pushed t w) = pushed (s+t) w := by
  rw [pushed,pushed,pushed,stepWord,stepWord,stepWord,List.map_map]
  refine List.map_congr_left fun p _ => Prod.ext rfl ?_
  ext x
  change p.2 (x - along s - along t) = p.2 (x - along (s+t))
  rw [along,along,along,add_smul,sub_add_eq_sub_sub]

#print axioms TimeForms.along
#print axioms TimeForms.along_apply
#print axioms TimeForms.along_time
#print axioms TimeForms.along_flip
#print axioms TimeForms.vec_ray
#print axioms TimeForms.pushed
#print axioms TimeForms.pushed_zero
#print axioms TimeForms.pushed_append
#print axioms TimeForms.pushed_add

end TimeForms
end
