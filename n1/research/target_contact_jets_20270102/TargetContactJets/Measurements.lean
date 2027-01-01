import TargetContactJets.Germs

/-! Build the sector transforms before solving any of the numerical equations. The geometry fixes the Borel box split, independently of spectator values and all jet orders. -/

namespace TargetContactJets
noncomputable section
open MeasureTheory Filter Topology
open scoped ContDiff
open TargetGradedClusters TargetPlaneJets
variable {ι : Type*} {d : ι → ℕ}
open TargetEnclosingTest
variable {V : Type*} {n : ℕ}
structure Frame (n : ℕ) where
  a : Local n
  δ : ℝ
  positive : 0 < δ
  center : GoT.E4
  D : ℝ
  large : 1 ≤ D

structure Choice (f : Frame n) where
  c : ℝ
  positive : 0 < c
  small : c ≤ 1/16
  axis : Index n → Fin 4
  left : Index n → Finset (Fin (n+1))
  split : ∀ z, f.D ≤ diam (arrangement f.center z) →
    Split (arrangement f.center z) (diam (arrangement f.center z) / aspect (Fin (n+1)))
      (axis z) (left z)

structure Measurement (V : Type*) (f : Frame n) where
  parity : V → Bool
  name : Fin (n+1) → V
  moments : Index n → List (V × Test 4) → ℂ
  joint : Index n → Test (4*(n+1)) →L[ℂ] ℂ
  χ : Test (4*(n+1))
  compact : HasCompactSupport ⇑χ
  fits : Fits f.a f.δ χ

def measured {f : Frame n} (m : Measurement V f) :=
  reduced m.χ m.compact m.joint

def available {f : Frame n} (c : Choice f) (m : Measurement V f) :=
  Input m.parity m.name f.a f.center f.D c.c c.axis c.left m.moments m.joint

theorem before_measurement (V : Type*) (f : Frame n) :
    ∃ c : Choice f, ∀ m : Measurement V f, available c m →
      Prices f.a f.δ m.joint := by
  obtain ⟨c,l,h,r⟩ := sector_prices (V:=V) f.a f.positive
  obtain ⟨axis,left,s,t⟩ := r f.center f.D f.large
  exact ⟨⟨c,l,h,axis,left,s⟩,fun m q => t _ _ _ _ q⟩

end
end TargetContactJets

#print axioms TargetContactJets.Frame
#print axioms TargetContactJets.Choice
#print axioms TargetContactJets.Measurement
#print axioms TargetContactJets.measured
#print axioms TargetContactJets.available
#print axioms TargetContactJets.before_measurement
