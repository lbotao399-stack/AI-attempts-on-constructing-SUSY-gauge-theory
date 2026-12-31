import TimeForms.SweepIntegral

/-! Compact parameter families need only the local kernels off the diagonals. -/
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

theorem family_bound (a : FieldNodes.PointClauses S P o) (hK : IsCompact K)
    (hc : ∀ j, HasCompactSupport (f j)) (h : ∀ t ∈ K, TimeOrdered (swept d f t))
    (A : Fin k → Label) : ∃ C : ℝ, ∀ t ∈ K, ‖S k A (swept d f t)‖ ≤ C := by
  have e := tube_compact hK hc d
  obtain ⟨C,b⟩ := (hK.prod e).exists_bound_of_continuousOn (entry_cont a h A)
  refine ⟨C * (volume (tube K d f)).toReal,?_⟩
  intro t ht
  rw [a.kernel _ _ _ (h t ht)]
  change ‖∫ x, entry P A (swept d f t) x‖ ≤ _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (tube_zero P A ht)]
  exact norm_setIntegral_le_of_norm_le_const e.measure_lt_top fun x hx => b (t,x) ⟨ht,hx⟩

theorem ofFn_val (S : Schwinger) (m : Fin k → Mark) :
    FieldNodes.val S (List.ofFn m) = S k (fun j => (m j).1) (fun j => (m j).2) := by
  generalize he : List.ofFn m = l
  have hk : k = l.length := by rw [← he,List.length_ofFn]
  subst k
  have hm : m = l.get := List.ofFn_injective (he.trans (List.ofFn_get l).symm)
  rw [hm]
  rfl

theorem ofFn_time (m : Fin k → Mark) :
    FieldNodes.Ordered (List.ofFn m) ↔ TimeOrdered (fun j => (m j).2) := by
  generalize he : List.ofFn m = l
  have hk : k = l.length := by rw [← he,List.length_ofFn]
  subst k
  have hm : m = l.get := List.ofFn_injective (he.trans (List.ofFn_get l).symm)
  rw [hm]
  refine ⟨as_time,fun h => ⟨?_,List.pairwise_iff_get.mpr h.2⟩⟩
  intro p hp
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hp
  exact h.1 j

#print axioms TimeForms.family_bound
#print axioms TimeForms.ofFn_val
#print axioms TimeForms.ofFn_time

end TimeForms
end
