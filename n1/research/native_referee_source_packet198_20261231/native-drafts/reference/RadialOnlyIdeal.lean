import RadialGaugeCovariance

/-! The two finite radialization directions for the actual
classical/ordinary ideals. No global quantum gauge choice.
For a fixed raw polynomial P take finite order beyond every
derivative appearing in its finite monomial expansion.

Classical direction: finite-degree Cayley gauge corrections kill
successive homogeneous radial defect x·A jets, preserve every
covariant jet at origin since g(0)=1. Taylor truncate transformed
A to the matched finite order, which is exactly radial because all
corresponding homogeneous radial defects vanish. Taylor ψ unchanged
at its needed jet order. This gives an actual globally radial Smooth.

Ordinary direction: take finite Taylor polynomial B=dA and ψ;
B is closed degree by degree, no free equations. Set radial
A_{n+1,σ}=x^ρ B_{n,ρσ}/(n+2), which reproduces all required ordinary
curvature jets and is exactly radial. Thus ordinary evaluations
agree at the chosen finite order.
-/
noncomputable section
open LatticeGap
open LinearJets.RadialRaw
namespace LinearJets.RadialOnly

/-- Equality of value under the natural exterior coordinate
identification may equivalently be stated as zero equivalence,
avoiding a transport between syntactically different Smooth.size. -/
structure FiniteClassicalRadialization : Prop where
  covariant : ∀ (Φ:Smooth)(P:Raw),∃ Ψ:Smooth,Constraint Ψ ∧
      (Φ.value P=0↔Ψ.value P=0)
  ordinary : ∀ (Φ:Smooth)(P:Raw),∃ Ψ:Smooth,Constraint Ψ ∧
      (linValue Φ P=0↔linValue Ψ P=0)

theorem radial_ideal_from_finite_actual
    (h:FiniteClassicalRadialization)(P:Raw):
    P∈classicalZero↔expandL P∈ordinaryZero:=by
  constructor
  · intro hp
    rw[classicalZero,Submodule.mem_iInf] at hp
    rw[ordinaryZero,Submodule.mem_iInf]
    intro Φ
    obtain⟨Ψ,rad,e⟩:=h.ordinary Φ(expand P)
    change linValue Φ(expand P)=0
    apply e.mpr
    rw[←actualRadialEvaluation Ψ rad P]
    exact hp Ψ
  · intro hp
    rw[ordinaryZero,Submodule.mem_iInf] at hp
    rw[classicalZero,Submodule.mem_iInf]
    intro Φ
    obtain⟨Ψ,rad,e⟩:=h.covariant Φ P
    change Φ.value P=0
    apply e.mpr
    rw[actualRadialEvaluation Ψ rad P]
    exact hp Ψ

def literalGeometry (h:FiniteClassicalRadialization):RadialGaussian.RawGeometryFacts where
  radial_ideal:=radial_ideal_from_finite_actual h
  translated_ordinary_ideal:=RadialGaussian.actual_translated_ordinary_ideal
  complex_rotation_ideal:=RadialGaussian.actualComplexRotationIdeal

#print axioms LinearJets.RadialOnly.radial_ideal_from_finite_actual
#print axioms LinearJets.RadialOnly.literalGeometry
end LinearJets.RadialOnly
