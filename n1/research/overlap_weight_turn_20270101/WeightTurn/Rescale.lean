import LatticeCharacter.Labels

/-! Geometric dilations on the actual smooth data. The space argument is scaled by t squared, the connection by t squared and the gluino by t cubed. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter
namespace WeightTurn

abbrev Vec := R4 → Fin 3 → ℂ

def space (t : ℝ) : R4 →L[ℝ] R4 := t^2 • ContinuousLinearMap.id ℝ R4

def pullVec (t : ℝ) (v : Vec) : Vec := v ∘ space t

theorem pull_s (t : ℝ) {v : Vec} (h : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (pullVec t v) := h.comp (space t).contDiff

theorem pull_partial (t : ℝ) (a : Fin 4) {v : Vec} (h : ContDiff ℝ ∞ v) :
    partialD a (pullVec t v) = fun x => (t : ℂ)^2 • pullVec t (partialD a v) x := by
  funext x
  have hd : fderiv ℝ (pullVec t v) x = (fderiv ℝ v (space t x)).comp (space t) :=
    ((h.differentiable (by norm_num) _).hasFDerivAt.comp x (space t).hasFDerivAt).fderiv
  unfold partialD
  rw [hd, ContinuousLinearMap.comp_apply]
  change fderiv ℝ v (space t x) (t^2 • (Pi.single a 1 : R4)) = _
  rw [map_smul]
  funext j
  simp [pullVec,Complex.real_smul]

def field (t : ℝ) (Φ : Smooth) : Smooth where
  A a x := t^2 • Φ.A a (space t x)
  A_smooth a := ((Φ.A_smooth a).comp (space t).contDiff).const_smul _
  size := Φ.size
  ψ k α x := (t : ℂ)^3 • Φ.ψ k α (space t x)
  ψ_smooth k α := ((Φ.ψ_smooth k α).comp (space t).contDiff).const_smul _

theorem potential (t : ℝ) (Φ : Smooth) (a : Fin 4) :
    (field t Φ).pot a = fun x => (t : ℂ)^2 • pullVec t (Φ.pot a) x := by
  funext x j
  simp [field, Smooth.pot, pullVec]

end WeightTurn

#print axioms WeightTurn.pull_s
#print axioms WeightTurn.pull_partial
#print axioms WeightTurn.potential
