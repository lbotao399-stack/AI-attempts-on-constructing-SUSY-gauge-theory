import JetSpace

/-!
# Weyl plane waves on the complex null cone in the original gamma convention
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel SourcedLimits Module
namespace LinearJets

open Complex XuGap.ActualFiniteSU2OverlapU01

def ray (p : Point) (μ : Fin 4) : ℂ := spinEval p (momentum μ)
def polar (p : Point) (d : Bool) (α : Fin 4) : ℂ := spinEval p (chirality d (spinor α))
def strength (p : Point) (d : Bool) (ρ σ : Fin 4) : ℂ :=
  spinEval p (chirality d (curvatureSymbol ρ σ))

def dir1 (p : Point) (d : Bool) : Fin 4 → ℂ :=
  if d then ![-I*p (.inr 0),p (.inr 0),I*p (.inr 1),p (.inr 1)]
  else ![-I*p (.inl 0),p (.inl 0),I*p (.inl 1),-p (.inl 1)]

def dir2 (p : Point) (d : Bool) : Fin 4 → ℂ :=
  if d then ![I*p (.inr 1),p (.inr 1),I*p (.inr 0),-p (.inr 0)]
  else ![I*p (.inl 1),p (.inl 1),I*p (.inl 0),p (.inl 0)]

theorem ray_formula (p : Point) : ray p =
    ![-I * (p (.inl 0)*p (.inr 0) - p (.inl 1)*p (.inr 1)),
      p (.inl 0)*p (.inr 0) + p (.inl 1)*p (.inr 1),
      I * (p (.inl 1)*p (.inr 0) + p (.inl 0)*p (.inr 1)),
      p (.inl 0)*p (.inr 1) - p (.inl 1)*p (.inr 0)] := by
  funext i
  fin_cases i <;> simp [ray,momentum,spinEval,μ,μb,mul_add]

theorem polar_formula (p : Point) (d : Bool) :
    polar p d = if d then ![0,0,p (.inr 0),p (.inr 1)] else ![p (.inl 0),p (.inl 1),0,0] := by
  funext i
  cases d <;> fin_cases i <;> simp [polar,spinor,chirality,spinEval,μ,μb]

theorem dirac_wave (p : Point) (d : Bool) (α : Fin 4) :
    ∑ ν, ∑ β, gammaSpin ν α β * (ray p ν * polar p d β) = 0 := by
  rw [ray_formula,polar_formula]
  cases d <;> fin_cases α <;>
    simp [Fin.sum_univ_four,gammaSpin] <;>
    ring_nf <;> simp [Complex.I_sq]

theorem expand_ray (p : Point) (d : Bool) :
    ∃ a b : ℂ, ∀ ν, ray p ν = a * dir1 p d ν + b * dir2 p d ν := by
  rw [ray_formula]
  cases d
  · refine ⟨p (.inr 0),p (.inr 1),fun ν => ?_⟩
    fin_cases ν <;> simp [dir1,dir2] <;> ring
  · refine ⟨p (.inl 0),p (.inl 1),fun ν => ?_⟩
    fin_cases ν <;> simp [dir1,dir2] <;> ring

#print axioms LinearJets.ray
#print axioms LinearJets.polar
#print axioms LinearJets.strength
#print axioms LinearJets.dir1
#print axioms LinearJets.dir2
#print axioms LinearJets.ray_formula
#print axioms LinearJets.polar_formula
#print axioms LinearJets.dirac_wave
#print axioms LinearJets.expand_ray
end LinearJets
