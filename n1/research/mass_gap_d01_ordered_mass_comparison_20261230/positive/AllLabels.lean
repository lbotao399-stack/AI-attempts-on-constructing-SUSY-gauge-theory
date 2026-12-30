import PositiveMass.Band

/-! No condition on the two renormalizations. Compare every label with and without exact centering. -/
noncomputable section
namespace PositiveMass
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact LatticeDag.Ordered
variable {tr : Trajectory} {R : Renormalization tr} {D : Notes tr} {i N n B k : ℕ}
variable {z : ℕ → ℕ → Label → Test → ℂ} {w : Word} {η : ℝ}
open OrderedMass
variable {X : Notes tr} {F H : ℕ → ℕ → Word → ℂ}
variable {tr' : Trajectory} {S : Renormalization tr'} {W : Schwinger} {v : Vacua}
variable {cap : ℕ → ℝ}

def each (R : Renormalization (massless tr)) : Notes tr :=
  ⟨R,0,Set.univ,fun _ => id,1⟩

theorem means (h : passes D.mean (withMeans X)) :
    MassComparison (carry D) (mean (carry D)) D.mean ∧
    MassComparisonO (carry X) (LatticeDag.Ordered.meanO (carry X)) (withMeans X) :=
  ⟨Uniform.mass (D := D.mean) (R := carry D) (z := mean (carry D)) (centred_plain h),
    Uniform.massO (D := withMeans X) (R := carry X)
      (z := LatticeDag.Ordered.meanO (carry X)) (centred_ordered h)⟩

def EveryLabel (D X : Notes tr) : Prop :=
  D.G = Set.univ ∧ X.G = Set.univ ∧ D.z = 0 ∧ X.z = 0 ∧
  MassComparison (carry D) D.z D ∧
  MassComparisonO (carry X) X.z X ∧
  MassComparison (carry D) (mean (carry D)) D.mean ∧
  MassComparisonO (carry X) (LatticeDag.Ordered.meanO (carry X)) (withMeans X) ∧
  Uniform (Xi.corrA (carry D)) (Xi.corrA D.R) ∧ Uniform (corrAO (carry X)) (corrAO X.R)

theorem both (tr : Trajectory) (R O : Renormalization (massless tr))
    (hc : ∀ N, 0 < cap N) :
    ∃ (s : Trajectory) (D X : Notes s),
      massless s = massless tr ∧ common s cap ∧ D.R.ren = R.ren ∧ X.R.ren = O.ren ∧
      EveryLabel D X := by
  obtain ⟨s,D,X,he,hm,hR,hz,hg,_,_,hO,hy,hg',_,_,h⟩ :=
    positive (D := each (tr := tr) R) (X := each (tr := tr) O) zero_scalar zero_scalar hc
  have hm' := means h.2
  exact ⟨s,D,X,he,hm,hR,hO,hg,hg',hz,hy,h.1.raw.mass,h.1.ordered.massO,hm'.1,hm'.2,
    centred_plain h.2,centred_ordered h.2⟩

#print axioms PositiveMass.each
#print axioms PositiveMass.means
#print axioms PositiveMass.EveryLabel
#print axioms PositiveMass.both

end PositiveMass
end
