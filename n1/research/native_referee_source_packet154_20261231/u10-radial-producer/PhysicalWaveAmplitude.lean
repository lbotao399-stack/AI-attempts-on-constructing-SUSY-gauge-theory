import FreeOpsAssembly

/-! Literal measurable mass-shell amplitudes in ambient projected
spaces: no choice of polarization frame, no gauge-variant A field in
the output. Physical old time is coordinate3, ket phase +ip·x. -/
noncomputable section
open scoped BigOperators
open MeasureTheory Matrix
open LatticeGap XuGap.ActualFiniteSU2OverlapU01
namespace LinearJets.RadialGaussian

abbrev P3 := Fin 3 → ℝ

def energy (p : P3) : ℝ := Real.sqrt (∑ i, p i * p i)

def spatialEmbed (p : P3) : Fin 4 → ℝ := ![p 0,p 1,p 2,0]

def k (p : P3) (μ : Fin 4) : ℂ :=
  if μ = 3 then -(energy p : ℂ)
  else Complex.I * (spatialEmbed p μ : ℂ)

def transverse (p : P3) : Matrix (Fin 3) (Fin 3) ℂ :=
  fun i j => (if i=j then 1 else 0) -
    (p i : ℂ) * (p j : ℂ) / (energy p : ℂ)^2

def transverseColumn (p : P3) (μ : Fin 4) : Fin 3 → ℂ :=
  fun i => if μ=3 then 0 else
    (if i.val=μ.val then 1 else 0) -
      (p i : ℂ)*(spatialEmbed p μ : ℂ)/(energy p : ℂ)^2

/-- Old Maxwell F wave: measure d³p/(2π)^3, common factor sqrt(2/ω).
Norm Gram without this common factor equals reflected F kernel in
the bra-minus-ket Fourier convention e^{-ip r}. -/
def curvatureWave (p : P3) (ρ σ : Fin 4) : Fin 3 → ℂ :=
  (Real.sqrt (2 / energy p) : ℂ) •
    (k p ρ • transverseColumn p σ - k p σ • transverseColumn p ρ)

def oldC : Matrix (Fin 4) (Fin 4) ℂ := -oldCinv

def spatialSlash (p : P3) : Matrix (Fin 4) (Fin 4) ℂ :=
  ∑ μ : Fin 4, (spatialEmbed p μ : ℂ) • gammaSpin μ

/-- Minus projector uses ket phase +ipx, conjugate bra phase -ipx.
Its transpose is projected to the Dirac kernel D(k). -/
def spinProjector (p : P3) : Matrix (Fin 4) (Fin 4) ℂ :=
  (1/2 : ℂ) • (1 - (Complex.I/(energy p : ℂ)) •
    (oldC * gammaSpin 3 * spatialSlash p * oldCinv))

def spinorWave (p : P3) (α : Fin 4) : Fin 4 → ℂ :=
  fun i => (Real.sqrt 2 : ℂ) * spinProjector p i α

def derivativeWave (p : P3) (ds : List (Fin 4)) : ℂ := (ds.map (k p)).prod

def evenWave (p : P3) : Factor → (Fin 3 × Fin 3 → ℂ)
  | (.curv ds ρ σ,a) => fun i =>
      if i.1=a then derivativeWave p ds * curvatureWave p ρ σ i.2 else 0
  | (.gluino _ _,_) => 0

def oddWave (p : P3) : Factor → (Fin 3 × Fin 4 → ℂ)
  | (.gluino ds α,a) => fun i =>
      if i.1=a then derivativeWave p ds * spinorWave p α i.2 else 0
  | (.curv _ _ _,_) => 0

def positivePhase (p : P3) (t : ℝ) (x : P3) : ℂ :=
  Complex.exp (-(energy p * t : ℝ) + Complex.I * ∑ i, (p i * x i : ℝ))

def shellMeasure : Measure P3 :=
  ENNReal.ofReal ((2 * Real.pi)^3)⁻¹ • volume

#print axioms LinearJets.RadialGaussian.curvatureWave
#print axioms LinearJets.RadialGaussian.spinProjector
#print axioms LinearJets.RadialGaussian.evenWave
#print axioms LinearJets.RadialGaussian.oddWave
#print axioms LinearJets.RadialGaussian.shellMeasure
end LinearJets.RadialGaussian
