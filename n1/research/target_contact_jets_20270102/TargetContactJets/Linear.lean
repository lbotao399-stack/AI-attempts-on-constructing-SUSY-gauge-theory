import TargetContactJets.Germs

/-! Real-linear operator on all lists and all momenta, allowing conjugation and order-reversal signs. Each individual evaluation uses a finite sum. -/

namespace TargetContactJets
noncomputable section
open MeasureTheory Filter Topology
open scoped ContDiff
open TargetGradedClusters TargetPlaneJets
variable {ι : Type*} {d : ι → ℕ} {m : ℕ}
open scoped ComplexConjugate
variable {R : Type*}
def trunc (i : ι) (h : ℤ) (p : Chart (4*d i)) : Data d →ₗ[ℝ] ℂ :=
  ∑ k ∈ Finset.range (h+1).toNat, ∑ a : Fin k → Fin (4*d i),
    productAt p a • (LinearMap.proj (R:=ℝ) (φ:=fun _ : Coord d => ℂ) ⟨i,k,a⟩)

theorem trunc_apply (i : ι) (h : ℤ) (p : Chart (4*d i)) (u : Data d) :
    trunc i h p u = cut u i h p := by
  simp only [trunc,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,LinearMap.proj_apply,
    cut,through,block]

def reflection (b : Bool) : ℂ →ₗ[ℝ] ℂ :=
  if b then Complex.conjCLE.toLinearEquiv.toLinearMap else LinearMap.id

def termMap (a : Atom d m) (h : ℤ) (p : Chart (4*m)) : Data d →ₗ[ℝ] ℂ :=
  (reflection a.flipped).comp
    (a.factor p • trunc a.child (h-a.degree) (merge a.dest p))

theorem termMap_apply (a : Atom d m) (h : ℤ) (p : Chart (4*m)) (u : Data d) :
    termMap a h p u = numberTerm a u h p := by
  rw [termMap,LinearMap.comp_apply,LinearMap.smul_apply,smul_eq_mul,trunc_apply]
  unfold numberTerm reflection orient
  cases a.flipped <;> rfl

abbrev Output (system : R → Row d) :=
  (i : R) → Chart (4*(system i).inputs) → ℂ

def operator (system : R → Row d) : Data d →ₗ[ℝ] Output system :=
  LinearMap.pi fun i => LinearMap.pi fun p =>
    ∑ j, termMap ((system i).terms j) (system i).budget p

def target (system : R → Row d) : Output system :=
  fun i => (system i).rhs

theorem operator_apply (system : R → Row d) (u : Data d)
    (i : R) (p : Chart (4*(system i).inputs)) :
    operator system u i p = value (system i) u p := by
  simp only [operator,LinearMap.pi_apply,LinearMap.sum_apply,termMap_apply,value]

end
end TargetContactJets

#print axioms TargetContactJets.trunc
#print axioms TargetContactJets.trunc_apply
#print axioms TargetContactJets.reflection
#print axioms TargetContactJets.termMap
#print axioms TargetContactJets.termMap_apply
#print axioms TargetContactJets.Output
#print axioms TargetContactJets.operator
#print axioms TargetContactJets.target
#print axioms TargetContactJets.operator_apply
