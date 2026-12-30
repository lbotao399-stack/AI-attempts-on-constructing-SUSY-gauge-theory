import PositiveMass.Together
import PositiveMass.Massless
import PositiveMass.Average
import OrderedMass.Result

/-! The two mass quantifiers. No input giving a continuum theory is assumed in the comparison itself. -/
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
variable {L : Selection D.R → Mixture} {Y : Xi.Auxiliary (keep D.R L)}
variable {E : FieldNodes.Euclid (keep D.R L)} {a : FieldNodes.Names}

def Claim : Prop :=
  OrderedMass.Claim ∧
  (LatticeGap.Final ↔ StrictFinal) ∧ (LatticeGap.FinalAE ↔ StrictAE) ∧
  (∀ cap : ℕ → ℝ, (∀ N, 0 < cap N) → (LatticeGap.FinalMassless ↔ CommonFinal cap)) ∧
  (∀ (tr : Trajectory) (R O : Renormalization (massless tr)) (cap : ℕ → ℝ), (∀ N, 0 < cap N) →
    ∃ (s : Trajectory) (D X : Notes s),
      massless s = massless tr ∧ common s cap ∧ D.R.ren = R.ren ∧ X.R.ren = O.ren ∧
      EveryLabel D X) ∧
  (∀ (tr : Trajectory) (D X : Notes tr) (cap : ℕ → ℝ) (A : ℕ → ℝ → Prop),
    LocalScalar D.z → LocalScalar X.z → (∀ N, 0 < cap N) → (∀ N, ∀ᶠ m in 𝓝 (0:ℝ), A N m) →
    ∃ r : ℕ → ℝ, (∀ N, 0 < r N ∧ r N < cap N) ∧
      ∀ m : ℕ → ℕ → ℝ, ∀ h₀ : ∀ i N, 0 ≤ m i N, (∀ i N, m i N ≤ r N) →
        ∃ hl : admissible tr m, (∀ i N, A N (m i N)) ∧
          controls (retune D m h₀ hl) (retune X m h₀ hl)) ∧
  (∀ (tr : Trajectory) (D X : Notes tr) (h : controls D X)
      (L : Selection D.R → Mixture) (Y : Xi.Auxiliary (keep D.R L))
      (E : FieldNodes.Euclid (keep D.R L)) (a : FieldNodes.Names),
    Five D X E a → 0 < D.a₀ → OneMap.Renorm Y (origin D) → referenceContact D X → graph h Y E a)

theorem verified : Claim :=
  ⟨OrderedMass.verified,strict_final,strict_ae,fun _ => common_final,
    fun tr R O _ => both tr R O,fun _ _ _ _ _ => band,fun _ _ _ h _ _ _ _ => joined h⟩

#print axioms PositiveMass.Claim
#print axioms PositiveMass.verified

end PositiveMass
end
