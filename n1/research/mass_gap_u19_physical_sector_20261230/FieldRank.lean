import LatticeGap.Nonfree
import LatticeGap.Checks.Tube
import LatticeDag.FieldNodes
import GoT.Lib.Shrink
import GoT.Lib.Labels

/-! A nonsingular matrix of ordered two-point values detects independent
fields. Apply it to derivatives to detect independence modulo numbers. -/
noncomputable section
open Filter MeasureTheory GoT LatticeGap LatticeDag.FieldNodes Module
open scoped InnerProductSpace Topology
namespace PhysicalSector

variable {T : Theory} {d : ℕ}

/-- Linear dependence of field operators is visible at every strict
Euclidean time separation. The coefficient acts on the second slot. -/
theorem relation {V : Fin d → T.L} {W : T.L} {c : Fin d → ℂ}
    {F : Fin d → (Fin 2 → Fin 4 → ℂ) → ℂ}
    (h : ∀ j, Continues T ![W, V j] (F j))
    (z : ∑ j, c j • T.field (V j) = 0)
    {x : Fin 2 → E4} (hx : ∀ i j, i < j → x i 0 < x j 0) :
    ∑ j, c j * F j (euclid x) = 0 := by
  have a : Continues T ![W, 0] (fun _ => 0) :=
    ⟨differentiableOn_const _, fun f _ => by simp [List.ofFn_succ]⟩
  have b : Continues T ![W, 0] (fun y => ∑ j, c j * F j y) := by
    refine ⟨DifferentiableOn.sum fun j _ => (h j).1.const_mul _, fun f hf => ?_⟩
    let L : (Test →ₗ[ℂ] Module.End ℂ T.U.smooth) →ₗ[ℂ] ℂ :=
      (innerSL ℂ (T.Ω : T.H)).toLinearMap ∘ₗ T.U.smooth.subtype ∘ₗ
        T.field W (f 0) ∘ₗ LinearMap.applyₗ T.Ω ∘ₗ LinearMap.applyₗ (f 1)
    have e : ∑ j, c j * ⟪(T.Ω : T.H),
        ((List.ofFn fun i => T.field (![W, V j] i) (f i)).prod T.Ω : T.H)⟫_ℂ =
        ⟪(T.Ω : T.H), ((List.ofFn fun i => T.field (![W, 0] i) (f i)).prod T.Ω : T.H)⟫_ℂ := by
      have t := congrArg L z
      rw [map_sum, map_zero] at t
      simp only [map_smul, smul_eq_mul] at t
      simpa [L, List.ofFn_succ] using t
    rw [← e]
    refine (tendsto_finset_sum _ (fun j _ => ((h j).2 f hf).const_mul (c j))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    simp only [Finset.sum_mul, mul_assoc]
    rw [integral_finset_sum]
    · exact Finset.sum_congr rfl fun j _ => (integral_const_mul _ _).symm
    · exact fun j _ => (integrable_smear (h j).1 f hf hε).const_mul _
  exact continues_unique_euclid b a hx

theorem columns {Y : Type*} [AddCommGroup Y] [Module ℂ Y] (v : Fin d → Y)
    (A : Matrix (Fin d) (Fin d) ℂ) (inv : A.det ≠ 0)
    (h : ∀ c : Fin d → ℂ, ∑ j, c j • v j = 0 → ∀ i, ∑ j, c j * A i j = 0) :
    LinearIndependent ℂ v := by
  refine Fintype.linearIndependent_iff.mpr fun c z j => ?_
  suffices c = 0 from congrFun this j
  apply Matrix.eq_zero_of_mulVec_eq_zero inv
  funext i
  change ∑ j, A i j * c j = 0
  exact (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans (h c z i)

set_option maxHeartbeats 800000 in
theorem independent {V W : Fin d → T.L} {x : Fin d → Fin 2 → E4}
    {F : Fin d → Fin d → (Fin 2 → Fin 4 → ℂ) → ℂ}
    (h : ∀ i j, Continues T ![W i, V j] (F i j))
    (hx : ∀ k i j, i < j → x k i 0 < x k j 0)
    (inv : (Matrix.of fun i j => F i j (euclid (x i))).det ≠ 0) :
    LinearIndependent ℂ (fun j => T.field (V j)) := by
  exact columns (fun j => T.field (V j)) _ inv (fun c z i =>
    relation (T := T) (V := V) (W := W i) (F := F i) (c := c) (h i) z (hx i))

theorem independent_rank {L H : Type*} [AddCommGroup L] [Module ℂ L] [FiniteDimensional ℂ L]
    [AddCommGroup H] [Module ℂ H] (A : L →ₗ[ℂ] H) (V : Fin d → L)
    (h : LinearIndependent ℂ (fun j => A (V j))) :
    d + finrank ℂ (LinearMap.ker A) ≤ finrank ℂ L := by
  have t : LinearIndependent ℂ (fun j => A.rangeRestrict (V j)) :=
    LinearIndependent.of_comp (LinearMap.range A).subtype h
  have m : d ≤ finrank ℂ (LinearMap.range A) := by
    simpa using t.fintype_card_le_finrank
  exact (Nat.add_le_add_right m _).trans_eq A.finrank_range_add_finrank_ker

theorem derivative_of_number (h : Fields T) {V : T.L} {c : ℂ}
    (e : ∀ (f : Test) v, T.field V f v = (c * ∫ x, f x) • v) :
    T.field (T.der 0 V) = 0 := by
  refine LinearMap.ext fun f => LinearMap.ext fun v => ?_
  rw [h.field_der V 0 f _ (dt_apply 0 f), LinearMap.smul_apply, e,
    integral_der f _ _ (dt_apply 0 f), mul_zero, zero_smul, smul_zero]
  rfl

#print axioms PhysicalSector.relation
#print axioms PhysicalSector.columns
#print axioms PhysicalSector.independent
#print axioms PhysicalSector.independent_rank
#print axioms PhysicalSector.derivative_of_number
end PhysicalSector
