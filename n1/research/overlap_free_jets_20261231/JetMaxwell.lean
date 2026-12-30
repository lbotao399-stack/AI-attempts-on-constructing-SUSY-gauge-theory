import JetWave

/-!
# Closed and co-closed curvature polarisations of both chiralities
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel SourcedLimits Module
namespace LinearJets

open Complex

def alternating (a b c d e f : ℂ) : Fin 4 → Fin 4 → ℂ :=
  ![![0,a,b,c],![-a,0,d,e],![-b,-d,0,f],![-c,-e,-f,0]]

theorem map_curvature (L : Weyl →ₗ[ℂ] ℂ) (ρ σ : Fin 4) :
    L (curvatureSymbol ρ σ) = alternating
      (-2*I * (L (left 0 1) + L (right 0 1)))
      (L (left 0 0) + L (left 1 1) + (L (right 0 0) + L (right 1 1)))
      (-I * (L (left 0 0) - L (left 1 1) - (L (right 0 0) - L (right 1 1))))
      (I * (L (left 0 0) - L (left 1 1) + (L (right 0 0) - L (right 1 1))))
      (L (left 0 0) + L (left 1 1) - (L (right 0 0) + L (right 1 1)))
      (2*I * (L (left 0 1) - L (right 0 1))) ρ σ := by
  fin_cases ρ <;> fin_cases σ <;>
    simp [curvatureSymbol,alternating] <;> ring

theorem strength_l (p : Point) (ρ σ : Fin 4) :
    strength p false ρ σ =
      let a := p (.inl 0)
      let b := p (.inl 1)
      alternating (-2*I*(a*b)) (a*a+b*b) (-I*(a*a-b*b)) (I*(a*a-b*b))
        (a*a+b*b) (2*I*(a*b)) ρ σ := by
  change ((spinEval p).toLinearMap.comp (chirality false)) (curvatureSymbol ρ σ) = _
  rw [map_curvature]
  simp [spinEval,chirality,left,right,μ,μb]

theorem strength_r (p : Point) (ρ σ : Fin 4) :
    strength p true ρ σ =
      let a := p (.inr 0)
      let b := p (.inr 1)
      alternating (-2*I*(a*b)) (a*a+b*b) (I*(a*a-b*b)) (I*(a*a-b*b))
        (-(a*a+b*b)) (-2*I*(a*b)) ρ σ := by
  change ((spinEval p).toLinearMap.comp (chirality true)) (curvatureSymbol ρ σ) = _
  rw [map_curvature]
  simp [spinEval,chirality,left,right,μ,μb]
  congr 2
  ring

theorem strength_wedge (p : Point) (d : Bool) (ρ σ : Fin 4) :
    strength p d ρ σ = dir1 p d ρ * dir2 p d σ - dir1 p d σ * dir2 p d ρ := by
  cases d <;> simp only [strength_l,strength_r] <;>
    fin_cases ρ <;> fin_cases σ <;>
    simp [alternating,dir1,dir2] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

theorem strength_anti (p : Point) (d : Bool) (ρ σ : Fin 4) :
    strength p d ρ σ = -strength p d σ ρ := by
  rw [strength_wedge,strength_wedge,neg_sub]

theorem strength_closed (p : Point) (d : Bool) (ν ρ σ : Fin 4) :
    ray p ρ * strength p d ν σ - ray p σ * strength p d ν ρ = ray p ν * strength p d ρ σ := by
  obtain ⟨a,b,e⟩ := expand_ray p d
  simp only [e,strength_wedge]
  ring

theorem null_dirs (p : Point) (d : Bool) :
    (∑ ν, ray p ν * dir1 p d ν) = 0 ∧ (∑ ν, ray p ν * dir2 p d ν) = 0 := by
  rw [ray_formula]
  cases d <;> constructor <;> simp [Fin.sum_univ_four,dir1,dir2] <;>
    ring_nf <;> simp [Complex.I_sq]

theorem strength_coclosed (p : Point) (d : Bool) (σ : Fin 4) :
    ∑ ν, ray p ν * strength p d ν σ = 0 := by
  simp only [strength_wedge,mul_sub,← mul_assoc,Finset.sum_sub_distrib]
  have r (ν) : ray p ν * dir1 p d σ * dir2 p d ν = ray p ν * dir2 p d ν * dir1 p d σ := by ring
  simp only [r,← Finset.sum_mul,(null_dirs p d).1,(null_dirs p d).2,zero_mul,sub_zero]

#print axioms LinearJets.alternating
#print axioms LinearJets.map_curvature
#print axioms LinearJets.strength_l
#print axioms LinearJets.strength_r
#print axioms LinearJets.strength_wedge
#print axioms LinearJets.strength_anti
#print axioms LinearJets.strength_closed
#print axioms LinearJets.null_dirs
#print axioms LinearJets.strength_coclosed
end LinearJets
