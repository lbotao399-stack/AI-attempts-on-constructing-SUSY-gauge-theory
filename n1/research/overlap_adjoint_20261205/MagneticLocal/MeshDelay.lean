import MeshColumn

/-!
# Delaying the terminal scale at fixed mesh
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators ComplexConjugate
open Filter Topology MeasureTheory Matrix Module Submodule
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Config linkMeasure Site Op)
open XuGap.MagneticMixedDerivatives947 (MagCoord)
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 5000

variable {m n k : ℕ} [NeZero n] [NeZero m]
variable {σ : HistoryScale} {t : PrimaryHistory}
variable {S : MagneticScales} {p : PatchChoice} {W R J r e : ℝ}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
variable {v : Chosen p S σ.provider.ceiling σ.provider.a r J R e}
variable {w : VacuumTime S σ.provider.ceiling σ.provider.a r W}
variable {U V : Config S.n} {b : Micro S} {d : ℝ}
local instance (b : Micro S) : NeZero b.side := ⟨(micro_side b).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
variable {a : 2 < m} {i j : FlatSite m}

variable {B D : ℝ} {s : Selection} {L : List Stencil}

theorem mesh_delay (m : ℕ) [NeZero m] (D B J R : ℝ) (s : Selection)
    (p : 0 ≤ D) (a : 0 ≤ B) (v : 0 ≤ R)
    {ε : ℝ → ℝ} (he : Tendsto ε atTop (𝓝 0)) :
    ∀ᶠ x : ℝ in atTop, ∀ n : ℕ, targetSide x ≤ n →
      remainderCap D B J s * ε x ≤ (m:ℝ)⁻¹^8/8 ∧
      ∀ L, shortList L x R → stencilMass L ≤ J →
        stencilPrice L*shiftPrice D B*(n:ℝ)⁻¹ ≤ (m:ℝ)⁻¹^8/144 := by
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have t : Tendsto (fun x => remainderCap D B J s * ε x) atTop (𝓝 0) := by
    simpa using he.const_mul (remainderCap D B J s)
  filter_upwards [side_late (144*(m:ℝ)^8*(4*(1+R)*J)*shiftPrice D B) 1,
    t.eventually (ge_mem_nhds (by positivity : (0:ℝ) < (m:ℝ)⁻¹^8/8))] with x h g
  intro n hn
  refine ⟨g,?_⟩
  intro L r b
  rw [pow_one] at h
  have z := (target_positive x).trans_le hn
  rw [←div_eq_mul_inv,div_le_iff₀ z]
  refine (mul_le_mul_of_nonneg_right (short_list_cost r b v) (shiftPrice_nonneg p a)).trans ?_
  rw [inv_pow]
  field_simp
  rw [le_div_iff₀ (by positivity)]
  linarith only [h,hn]

omit [NeZero m] in
theorem mesh_budget (F : Band U B) (a : F.A = projectionPrice)
    (p : Fits D B s J R S.x e S.n) (h : shortList L S.x R) (t : stencilMass L ≤ J)
    (b : remainderCap D B J s * e ≤ (m:ℝ)⁻¹^8/8)
    (c : stencilPrice L*shiftPrice D B*(S.n:ℝ)⁻¹ ≤ (m:ℝ)⁻¹^8/144) :
    e ≤ 1/2 ∧ stencilPrice L*shiftPrice D B*(S.n:ℝ)⁻¹ ≤ 1 ∧
      fullBudget F D s L e ≤ (m:ℝ)⁻¹^8/4 := by
  obtain ⟨q,r,_⟩ := fits_budget F a p h t
  have v := (mul_le_mul_of_nonneg_right (remainder_cap F D s a t) p.1).trans b
  refine ⟨q,r,?_⟩
  rw [fullBudget]
  linarith only [v,c]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.mesh_delay
#print axioms XuGap.MagneticGrid.mesh_budget
