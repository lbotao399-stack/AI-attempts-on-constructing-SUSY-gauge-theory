import TimeForms.AnyTranslation

/-! The difference of two kernels for the same readings, with the vacuum value retained at arity zero. -/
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
variable {σ : Trajectory} {T : Renormalization σ} {s t M : ℝ}
variable {K : Set ℝ} {f : Fin k → Test} {A : Fin k → Label} {d : Fin k → ℝ}
variable {x : Fin k → E4} {ε : ℝ}
open LatticeDag.ChargeWitness
variable {Q : LatticeGap.Programme} {E : FieldNodes.Euclid Q} {y₀ : E4}

def emptyPart (S : Schwinger) : Schwinger :=
  fun k A f => if k = 0 then S k A f else 0

def difference (P P' : FieldNodes.Points) : FieldNodes.Points :=
  fun k x => if k = 0 then P k x else P k x - P' k x

theorem difference_clauses {P' : FieldNodes.Points}
    (a : FieldNodes.PointClauses S P o) (b : FieldNodes.PointClauses S P' o) :
    FieldNodes.PointClauses (emptyPart S) (difference P P') o := by
  refine ⟨fun A f => by simpa [emptyPart] using a.empty A f,?_,?_,?_,?_⟩
  · intro k A
    by_cases e : k = 0
    · simpa [difference,e] using a.smooth k A
    simp only [difference, if_neg e, MultilinearMap.sub_apply]
    exact (a.smooth k A).sub (b.smooth k A)
  · intro k A f h
    by_cases e : k = 0
    · simpa [emptyPart,difference,e] using a.kernel k A f h
    simp only [emptyPart, difference, if_neg e, MultilinearMap.sub_apply, sub_mul]
    rw [integral_sub (FieldNodes.kernel_integrable a A h) (FieldNodes.kernel_integrable b A h),
      ← a.kernel _ _ _ h,← b.kernel _ _ _ h,sub_self]
  · intro k i j e A x h q
    have t : k ≠ 0 := by omega
    simp only [difference,if_neg t,MultilinearMap.sub_apply,a.even k i j e A x h q,b.even k i j e A x h q]
  · intro k i j e A x h q v
    have t : k ≠ 0 := by omega
    simp only [difference,if_neg t,MultilinearMap.sub_apply,a.odd k i j e A x h q v,b.odd k i j e A x h q v]
    abel

#print axioms TimeForms.emptyPart
#print axioms TimeForms.difference
#print axioms TimeForms.difference_clauses

end TimeForms
end
