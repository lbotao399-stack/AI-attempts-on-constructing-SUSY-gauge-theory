import VrySpan

/-!
# Simultaneously moving the two differences and the slab operator
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open scoped NNReal
open OsReflection CommonTime FieldReconstruction WordEstimate CommonReconstruction WordShift SlabTransfer
open SlabCoefficients SlabDensity SlabTrace InsertionEstimate
namespace MovingSlabs
variable {T : Theory}

variable {I : Type} {G : I → I → ℂ} {a : ℕ → SlabDensity.Pair I}
    {E : I → T.U.smooth} {R : ℝ}

theorem changing (g : Gram E G) (h : ∀ n, Board G (a n) R) (b : Weak G a)
    {x y : ℕ → I →₀ ℂ} {u v : T.H}
    (l : Tendsto (fun n => q E (x n)) atTop (𝓝 u)) (r : Tendsto (fun n => q E (y n)) atTop (𝓝 v)) :
    CauchySeq (fun n => form G (x n) ((a n).A (y n))) := by
  let err (m k : ℕ) := ‖q E (x m) - q E (x k)‖ * (R * ‖q E (y m)‖) +
    ‖q E (x k)‖ * (R * ‖q E (y m) - q E (y k)‖)
  let err₀ (k : ℕ) := ‖u - q E (x k)‖ * (R * ‖v‖) + ‖q E (x k)‖ * (R * ‖v - q E (y k)‖)
  have s : Tendsto err₀ atTop (𝓝 0) := by
    have z := (((tendsto_const_nhds (x := u)).sub l).norm.mul_const (R*‖v‖)).add
      (l.norm.mul (((tendsto_const_nhds (x := v)).sub r).norm.const_mul R))
    simpa [err₀] using z
  refine Metric.cauchySeq_iff.mpr fun ε e => ?_
  have p : 0 < ε/3 := by positivity
  obtain ⟨k,hk⟩ := (s.eventually (gt_mem_nhds p)).exists
  have t : Tendsto (fun m => err m k) atTop (𝓝 (err₀ k)) :=
    ((l.sub_const _).norm.mul (r.norm.const_mul R)).add
      (((r.sub_const _).norm.const_mul R).const_mul _)
  obtain ⟨N,uN⟩ := eventually_atTop.1 (t.eventually (gt_mem_nhds hk))
  obtain ⟨M,uM⟩ := Metric.cauchySeq_iff.mp (weak_sum b (x k) (y k)) _ p
  let f (n : ℕ) := form G (x k) ((a n).A (y k))
  have c (m) (z : N ≤ m) : dist (form G (x m) ((a m).A (y m))) (f m) < ε/3 :=
    (compare g (h m) _ _ _ _).trans_lt (uN m z)
  refine ⟨max N M,fun i hi j hj => ?_⟩
  have d : dist (f i) (f j) < ε/3 := uM i (le_of_max_le_right hi) j (le_of_max_le_right hj)
  refine (dist_triangle4 _ (f i) (f j) _).trans_lt ?_
  rw [dist_comm (f j)]
  exact (add_lt_add (add_lt_add (c i (le_of_max_le_left hi)) d)
    (c j (le_of_max_le_left hj))).trans_le (by linarith)

#print axioms MovingSlabs.changing
end MovingSlabs
