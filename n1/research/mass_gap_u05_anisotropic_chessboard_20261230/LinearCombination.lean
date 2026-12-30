import StripBound.Generators

/-! Finite linear combinations require the maximum of the two exponents and the union of the seminorms. -/
noncomputable section
namespace StripBound
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag LatticeDag.BoundsSplit
open scoped ComplexConjugate
open LatticeDag.FieldNodes
variable {o : Ops} {G : Points} {S : Schwinger}
variable {u v w z : Word} {p q : Mark} {f g : Test} {U V W : Label}
variable {a b t s δ ℓ ε : ℝ} {x y : E4} {j k m n : ℕ}
variable {θ : Fin 4 → Label → Label}
variable {F K : Packet}
variable {l l' : Word} {N M r : ℕ} {A : Finset Label} {h B X R κ : ℝ}
variable {tr : Trajectory} {D : Notes tr} {P : Budget D A}
variable {χ : Renormalization tr} {z₀ : MassLift.Scalar} {σ : Selection χ}
theorem Estimate.zero (q : PointClauses S G o) : Estimate S o 0 := by
  refine ⟨0,0,∅,le_rfl,?_⟩
  intro ε f a k F K
  rw [(through_labels q a F K).map_zero]
  simp

theorem Estimate.smul (q : PointClauses S G o) (c : ℂ) (a : Estimate S o V) :
    Estimate S o (c • V) := by
  obtain ⟨N,C,J,hC,r⟩ := a
  refine ⟨N,‖c‖*C,J,mul_nonneg (norm_nonneg _) hC,?_⟩
  intro ε f z k F K
  rw [(through_labels q z F K).map_smul c V,smul_eq_mul,norm_mul]
  exact (mul_le_mul_of_nonneg_left (r ε f z k F K) (norm_nonneg c)).trans_eq (by ring)

theorem widen {C : ℝ} {I J : Finset (ℕ × ℕ)} (hC : 0 ≤ C)
    (a : Near ε f) (k : ε ≤ 1) (l : n ≤ m) (s : I ⊆ J) (F K : Packet) (S : Schwinger) (o : Ops) :
    C/ε^n * meter I f * √(square S o F) * √(square S o K) ≤
      C/ε^m * meter J f * √(square S o F) * √(square S o K) := by
  have e := a.pos
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  exact mul_le_mul (div_le_div_of_nonneg_left hC (pow_pos e _) (pow_le_pow_of_le_one e.le k l))
    (meter_le s _) (meter_nonneg _ _) (by positivity)

theorem Estimate.add (q : PointClauses S G o) (a : Estimate S o U) (b : Estimate S o V) :
    Estimate S o (U+V) := by
  obtain ⟨N,C,J,hC,r⟩ := a
  obtain ⟨M,B,I,hB,w⟩ := b
  refine ⟨max N M,C+B,J ∪ I,add_nonneg hC hB,?_⟩
  intro ε f z k F K
  rw [(through_labels q z F K).map_add U V,add_div,add_mul,add_mul,add_mul]
  refine (norm_add_le _ _).trans (add_le_add ((r ε f z k F K).trans ?_)
    ((w ε f z k F K).trans ?_))
  · exact widen hC z k (le_max_left _ _) Finset.subset_union_left F K _ _
  exact widen hB z k (le_max_right _ _) Finset.subset_union_right F K _ _

theorem all_fields (e : Inputs χ z₀ D) (q : Laws σ.S G o)
    (d : Compatible G o D.θ) (V : Label) : Estimate σ.S o V := by
  have h : V ∈ Submodule.span ℂ D.G := by rw [e.conventions.span];trivial
  induction h using Submodule.span_induction with
  | mem V hv => exact estimate_generator e q d hv
  | zero => exact Estimate.zero q.pts
  | add _ _ _ _ j k => exact Estimate.add q.pts j k
  | smul c _ _ j => exact Estimate.smul q.pts c j

#print axioms StripBound.Estimate.zero
#print axioms StripBound.Estimate.smul
#print axioms StripBound.widen
#print axioms StripBound.Estimate.add
#print axioms StripBound.all_fields

end StripBound
end
