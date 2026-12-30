import WvSymbol

/-!
# Recover both chiralities and all momentum monomials from the original factors
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel SourcedLimits Module
namespace LinearJets

open Complex

theorem unscale {V : Type} [AddCommGroup V] [Module ℂ V] {S : Submodule ℂ V}
    {x : V} {z : ℂ} (hz : z ≠ 0) (h : z • x ∈ S) : x ∈ S := by
  simpa only [inv_smul_smul₀ hz] using S.smul_mem z⁻¹ h

theorem recover {V : Type} [AddCommGroup V] [Module ℂ V] {S : Submodule ℂ V}
    {x y : V} (h : x + y ∈ S) (k : x - y ∈ S) : x ∈ S ∧ y ∈ S := by
  constructor
  · apply unscale (z := 2) (by norm_num)
    rw [two_smul,show x + x = (x+y)+(x-y) by abel]
    exact S.add_mem h k
  · apply unscale (z := 2) (by norm_num)
    rw [two_smul,show y + y = (x+y)-(x-y) by abel]
    exact S.sub_mem h k

def slot (x : Weyl) : Spin →ₗ[ℂ] Weyl :=
  (LinearMap.mulRight ℂ x.1).prod (LinearMap.mulRight ℂ x.2)

theorem generated_pair {e : Bool} {r : ℕ} {x : Weyl} (hx : x ∈ generated e r)
    (i j : Fin 2) : multiply (μ i * μb j) x ∈ generated e (r + 1) := by
  let S := (generated e (r + 1)).comap (slot x)
  have h (ν : Fin 4) : momentum ν ∈ S := generated_step ν hx
  have a := recover (x := μ 0 * μb 0) (y := μ 1 * μb 1) (S := S) (h 1)
    (unscale (z := -I) (neg_ne_zero.mpr I_ne_zero) (h 0))
  have b := recover (x := μ 0 * μb 1) (y := μ 1 * μb 0) (S := S)
    (by rw [add_comm]; exact unscale (z := I) I_ne_zero (h 2)) (h 3)
  change μ i * μb j ∈ S
  fin_cases i <;> fin_cases j
  · exact a.1
  · exact b.1
  · exact b.2
  · exact a.2

theorem base_generated (e : Bool) (ρ σ : Fin 4) :
    (if e then curvatureSymbol ρ σ else spinor ρ) ∈ generated e 0 := by
  apply Submodule.subset_span
  refine ⟨[],ρ,σ,rfl,?_⟩
  ext <;> simp [moment,multiply]

theorem generated_even (i j : Fin 2) :
    left i j ∈ generated true 0 ∧ right i j ∈ generated true 0 := by
  let S := generated true 0
  have h (ρ σ : Fin 4) : curvatureSymbol ρ σ ∈ S := base_generated true ρ σ
  have off := recover (S := S) (x := left 0 1) (y := right 0 1)
    (unscale (z := -2 * I) (by simp) (h 0 1)) (unscale (z := 2 * I) (by simp) (h 2 3))
  have plus := recover (S := S) (x := left 0 0 + left 1 1)
    (y := right 0 0 + right 1 1) (h 0 2) (h 1 3)
  have minus := recover (S := S) (x := left 0 0 - left 1 1)
    (y := right 0 0 - right 1 1) (unscale (z := I) I_ne_zero (h 1 2))
    (unscale (z := -I) (neg_ne_zero.mpr I_ne_zero) (h 0 3))
  have l := recover plus.1 minus.1
  have r := recover plus.2 minus.2
  fin_cases i <;> fin_cases j
  · exact ⟨l.1,r.1⟩
  · exact off
  · simpa [left,right,mul_comm] using off
  · exact ⟨l.2,r.2⟩

theorem generated_odd (i : Fin 2) :
    (μ i, (0 : Spin)) ∈ generated false 0 ∧ ((0 : Spin), μb i) ∈ generated false 0 := by
  fin_cases i
  · exact ⟨base_generated false 0 0,base_generated false 2 0⟩
  · exact ⟨base_generated false 1 0,base_generated false 3 0⟩

#print axioms LinearJets.unscale
#print axioms LinearJets.recover
#print axioms LinearJets.slot
#print axioms LinearJets.generated_pair
#print axioms LinearJets.base_generated
#print axioms LinearJets.generated_even
#print axioms LinearJets.generated_odd
end LinearJets
