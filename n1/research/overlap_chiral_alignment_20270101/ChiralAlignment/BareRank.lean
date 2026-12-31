import ChiralAlignment.BareTest

/-! A finite theorem for every massless cutoff and the original programme. The coefficient map is injective on this plane before quotienting by continuum null fields. -/

noncomputable section

open Filter Topology Set Function
open LatticeGap LatticeGap.Xi LatticeDag LatticeDag.FieldNodes LatticeDag.Construct
open LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel
open scoped ComplexConjugate
namespace ChiralAlignment

variable {P : Programme} {X : LatticeGap.Xi.Auxiliary P} {n : Names}
  {R : Renormalization P.tr} {c d : ℂ}

def units (n : Names) (c d : ℂ) : Label × Label :=
  ((positive c)⁻¹ • n.φ,(negative c d)⁻¹ • n.φb)

theorem unit_pair (h : Bare R X n c d) (a : c ≠ 0) (b : d ≠ 0) (i N : ℕ) :
    Prod.map (rawMap R X i N) (rawMap R X i N) (units n c d) = (x,y) := by
  obtain ⟨u,v⟩ := scales a b
  obtain ⟨p,m⟩ := raw_columns h i N
  simp only [units,Prod.map,map_smul,p,m,inv_smul_smul₀ u,inv_smul_smul₀ v]

theorem bare_rank (h : Bare R X n c d) (a : c ≠ 0) (b : d ≠ 0)
    (i N : ℕ) {u v : ℂ} (z : R.ren i N (u • n.φ + v • n.φb) = 0) :
    u = 0 ∧ v = 0 := by
  have d₀ : rawMap R X i N (u • n.φ + v • n.φb) = 0 := by
    simp only [rawMap,LinearMap.smul_apply,LinearMap.comp_apply,z,map_zero,smul_zero]
  obtain ⟨p,m⟩ := raw_columns h i N
  rw [map_add,map_smul,map_smul,p,m,smul_smul,smul_smul] at d₀
  obtain ⟨r,t⟩ := independent d₀
  obtain ⟨A,B⟩ := scales a b
  exact ⟨(mul_eq_zero.mp r).resolve_right A,(mul_eq_zero.mp t).resolve_right B⟩

theorem massless_rank {D : BoundsSplit.Notes P.tr} (r : OneMap.Renorm X D)
    (li : ListConditions n) (z : P.tr.Massless) (i N : ℕ) {u v : ℂ}
    (w : P.R.ren i N (u • n.φ + v • n.φb) = 0) : u = 0 ∧ v = 0 := by
  obtain ⟨_,_,a,b,_,_,h⟩ := sources r li
  exact bare_rank (h z) a b i N w

theorem names_rank {D : BoundsSplit.Notes P.tr} (r : OneMap.Renorm X D)
    (li : ListConditions n) {u v : ℂ} (w : u • n.φ + v • n.φb = 0) :
    u = 0 ∧ v = 0 := by
  obtain ⟨_,_,a,b,_,h,_⟩ := sources r li
  exact bare_rank h a b 0 0 (by rw [w,map_zero])

end ChiralAlignment

#print axioms ChiralAlignment.unit_pair
#print axioms ChiralAlignment.bare_rank
#print axioms ChiralAlignment.massless_rank
#print axioms ChiralAlignment.names_rank
