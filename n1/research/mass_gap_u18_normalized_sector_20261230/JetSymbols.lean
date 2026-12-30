import PhysicalSector.Polarization
import LatticeDag.Split.Ring.FreeModel

/-! Leading values in the free algebra of the short-distance frame.
Translation in a lattice direction multiplies either chiral polynomial by
the corresponding component of the same null momentum. -/
noncomputable section
open LatticeGap LatticeDag.RingSplit.FreeModel
namespace PhysicalSector

def momentumWord (ds : List (Fin 4)) : Spin := (ds.map (momentum μ μb)).prod

def gaugePair : Letter → Spin × Spin
  | .curv ds i j => (leftFlux μ i j * momentumWord ds, rightFlux μb i j * momentumWord ds)
  | .gluino _ _ => 0

def weylPair : Letter → Spin × Spin
  | .curv _ _ _ => 0
  | .gluino ds α => (leftSpin μ α * momentumWord ds, rightSpin μb α * momentumWord ds)

def gaugeSymbol (b : Factor) : Lett := Pi.single b.2 (gaugePair b.1)

def weylSymbol (b : Factor) : Lett := Pi.single b.2 (weylPair b.1)

def jetSymbol : Raw →ₐ[ℂ] Alg :=
  FreeAlgebra.lift ℂ fun b => ev (gaugeSymbol b) + od (weylSymbol b)

abbrev SpinPoint := (Fin 2 ⊕ Fin 2) → ℂ

def spinAt (x : SpinPoint) : Spin →ₐ[ℂ] ℂ := MvPolynomial.aeval x

def componentAt (j : Fin 3 × Bool × SpinPoint) : Lett →ₗ[ℂ] ℂ :=
  (spinAt j.2.2).toLinearMap ∘ₗ
    (if j.2.1 then LinearMap.fst ℂ _ _ else LinearMap.snd ℂ _ _) ∘ₗ LinearMap.proj j.1

theorem component_separates (z : Lett) (h : ∀ j, componentAt j z = 0) : z = 0 := by
  funext a
  refine Prod.ext (MvPolynomial.funext fun x => ?_) (MvPolynomial.funext fun x => ?_)
  · change MvPolynomial.eval x (z a).1 = MvPolynomial.eval x (0 : Spin)
    rw [map_zero]
    exact h (a,true,x)
  · change MvPolynomial.eval x (z a).2 = MvPolynomial.eval x (0 : Spin)
    rw [map_zero]
    exact h (a,false,x)

theorem component_single (a b : Fin 3) (q : Bool) (x : SpinPoint) (w : Spin × Spin) :
    componentAt (a,q,x) (Pi.single b w) = if b = a then
      spinAt x (if q then w.1 else w.2) else 0 := by
  by_cases h : b = a
  · subst b
    cases q <;> simp [componentAt]
  cases q <;> simp [componentAt, h, Ne.symm h]

theorem spin_momentum (x : SpinPoint) (u v : Fin 2 → Spin) (i : Fin 4) :
    spinAt x (momentum u v i) = momentum (spinAt x ∘ u) (spinAt x ∘ v) i := by
  fin_cases i <;> simp [momentum, AlgHom.commutes]

theorem spin_word (x : SpinPoint) (ds : List (Fin 4)) :
    spinAt x (momentumWord ds) =
      (ds.map (momentum (spinAt x ∘ μ) (spinAt x ∘ μb))).prod := by
  induction ds with
  | nil => simp [momentumWord]
  | cons i ds ih =>
    simp only [momentumWord, List.map_cons, List.prod_cons, map_mul, spin_momentum] at ih ⊢
    rw [ih]

theorem spin_leftFlux (x : SpinPoint) (i j : Fin 4) :
    spinAt x (leftFlux μ i j) = leftFlux (spinAt x ∘ μ) i j := by
  have a : spinAt x ∘ (![1,0] : Fin 2 → Spin) = ![1,0] := by
    funext k; fin_cases k <;> simp
  have b : spinAt x ∘ (![0,1] : Fin 2 → Spin) = ![0,1] := by
    funext k; fin_cases k <;> simp
  simp only [leftFlux, exteriorPair, map_sub, map_mul, spin_momentum, a, b]

theorem spin_rightFlux (x : SpinPoint) (i j : Fin 4) :
    spinAt x (rightFlux μb i j) = rightFlux (spinAt x ∘ μb) i j := by
  have a : spinAt x ∘ (![1,0] : Fin 2 → Spin) = ![1,0] := by
    funext k; fin_cases k <;> simp
  have b : spinAt x ∘ (![0,1] : Fin 2 → Spin) = ![0,1] := by
    funext k; fin_cases k <;> simp
  simp only [rightFlux, exteriorPair, map_sub, map_mul, spin_momentum, a, b]

theorem spin_leftSpin (x : SpinPoint) (α : Fin 4) :
    spinAt x (leftSpin μ α) = leftSpin (spinAt x ∘ μ) α := by
  fin_cases α <;> simp [leftSpin]

theorem spin_rightSpin (x : SpinPoint) (α : Fin 4) :
    spinAt x (rightSpin μb α) = rightSpin (spinAt x ∘ μb) α := by
  fin_cases α <;> simp [rightSpin]

#print axioms PhysicalSector.momentumWord
#print axioms PhysicalSector.gaugePair
#print axioms PhysicalSector.weylPair
#print axioms PhysicalSector.gaugeSymbol
#print axioms PhysicalSector.weylSymbol
#print axioms PhysicalSector.jetSymbol
#print axioms PhysicalSector.SpinPoint
#print axioms PhysicalSector.spinAt
#print axioms PhysicalSector.componentAt
#print axioms PhysicalSector.component_separates
#print axioms PhysicalSector.component_single
#print axioms PhysicalSector.spin_momentum
#print axioms PhysicalSector.spin_word
#print axioms PhysicalSector.spin_leftFlux
#print axioms PhysicalSector.spin_rightFlux
#print axioms PhysicalSector.spin_leftSpin
#print axioms PhysicalSector.spin_rightSpin
end PhysicalSector
