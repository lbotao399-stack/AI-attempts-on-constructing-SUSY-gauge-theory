import ToVWord

/-! Weak point limits and weak Euclidean integrals are detected by the orthogonal complement. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open GoT GoT.Theory ChiralValues
namespace EuclideanTotal
variable {T : Theory} {B : T.U.BorelCalculus}
  {D : (E4 → ℂ) → Module.End ℂ T.U.smooth} {n : ℕ}

theorem point_mem (r : LocalCore.Translations T) (b : ZeroEstimate T) (a : Realizes B D)
    {V : Fin (n+1) → T.L} {x : Fin (n+1) → E4} {y : T.H}
    (p : Positive x) (u : AtPoints B D V x y) : y ∈ space T := by
  apply orthogonal
  intro w hw
  obtain ⟨h,d,z⟩ := u w
  apply tendsto_nhds_unique z
  refine tendsto_const_nhds.congr fun j => ?_
  exact (Submodule.inner_left_of_mem_orthogonal
    (symbol_mem r B (heat_bdd (p.1 (order x 0)).le)
      (ordered_mem r b a V x _ (fun i => compact (d i) j))) hw).symm

theorem packet_mem (r : LocalCore.Translations T) (b : ZeroEstimate T) (a : Realizes B D)
    {y : T.H} (u : Packet B D y) : y ∈ space T := by
  obtain ⟨m,V,g,F,p,q⟩ := u
  apply orthogonal
  intro w hw
  rw [q]
  have z : (fun x => g x * ⟪w,F x⟫_ℂ) =ᵐ[volume] fun _ => 0 := by
    filter_upwards [p] with x hx
    by_cases h : g x = 0
    · rw [h,zero_mul]
    obtain ⟨pos,ev⟩ := hx h
    exact mul_eq_zero_of_right _ (Submodule.inner_left_of_mem_orthogonal
      (point_mem r b a pos ev) hw)
  rw [integral_congr_ae z,integral_zero]

theorem dense_total {S : Set T.H} (h : Dense (Submodule.span ℂ S : Set T.H))
    (q : S ⊆ (space T : Set T.H)) : LocalCore.Total T.U T.localVectors := by
  have c : Submodule.span ℂ S ≤ space T := Submodule.span_le.mpr q
  intro y
  exact closure_minimal (show (Submodule.span ℂ S : Set T.H) ⊆ (space T : Set T.H) from c)
    (closed T) (h y)

#print axioms EuclideanTotal.point_mem
#print axioms EuclideanTotal.packet_mem
#print axioms EuclideanTotal.dense_total
end EuclideanTotal
