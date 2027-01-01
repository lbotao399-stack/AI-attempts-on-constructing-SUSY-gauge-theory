import TimeForms.Twist

/-! Two representatives one full period apart carry opposite spin signs. -/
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
variable {n : ℕ} [NeZero n]

def ray (d : ℤ) : Fin 4 → ℤ := fun μ => if μ = 3 then d else 0

theorem wraps_period (d : ℤ) (c : Fin n) : wraps n (d + n) c = wraps n d c + 1 := by
  refine wraps_unique (r := (c + cls n d).val) ?_ (by positivity) (by exact_mod_cast (c + cls n d).isLt)
  rw [add_cls]
  ring

theorem cls_period (n : ℕ) [NeZero n] (d : ℤ) : cls n (d + n) = cls n d := by
  apply Fin.ext
  simp [cls]

theorem ray_period (d : ℤ) (x : Site n) :
    (LatticeMove.translate (ray (d + n))).site x = (LatticeMove.translate (ray d)).site x := by
  apply site_ext
  intro μ
  change coord (shiftSite _ _) _ = coord (shiftSite _ _) _
  simp only [coord_shift, ray]
  split <;> simp [cls_period]

theorem ray_sign (d : ℤ) (x : Site n) : (LatticeMove.translate (ray (d + n))).sgn x =
    -(LatticeMove.translate (ray d)).sgn x := by
  rw [translate_sgn, translate_sgn]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (3 : Fin 4)),
      ← Finset.mul_prod_erase _ (fun μ => turnSign n (ray d μ) (coord x μ)) (Finset.mem_univ 3),
      ← neg_mul]
  congr 1
  · simp only [ray, if_true, turnSign, wraps_period, Int.even_add, Int.not_even_one]
    by_cases h : Even (wraps n d (coord x 3))
    · simp [h]
    · simp [h]

#print axioms TimeForms.ray
#print axioms TimeForms.wraps_period
#print axioms TimeForms.cls_period
#print axioms TimeForms.ray_period
#print axioms TimeForms.ray_sign

end TimeForms
end
