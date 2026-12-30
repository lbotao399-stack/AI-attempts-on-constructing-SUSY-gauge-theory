import PositiveMass.Magnetic

/-! Use the same exact plus field on A at positive mass and on the unmodified magnetic torus. -/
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
variable {P : Programme} {U : Xi.Auxiliary P} {V : Label}

theorem plus_everywhere (h : Xi.PlusExact U V) (he : U.R0 = P.R) (i N : ℕ) (f : Test) :
    Xi.plusA U i N f = P.R.field i N V f := by
  have h' := Xi.smear_of_exact h i N f
  rw [he] at h'
  funext u
  simp only [Xi.plusA,Renormalization.field,h']

theorem plus_in_A (h : Xi.PlusExact U V) (he : U.R0 = P.R) (s : Selection P.R) :
    Xi.PlusInA U s V := by
  intro f l _
  simp only [plus_everywhere h he,Xi.corrA,List.map_cons,List.prod_cons,sub_self]
  exact Xi.iterLim_const 0

theorem plus_in_P (h : Xi.PlusExact U V) (s : Selection P.R) (q e : ℕ → ℕ) :
    Xi.PlusInP U s q e V := by
  intro f g _
  simp only [Xi.pair_of_exact h,sub_self]
  exact Xi.iterLim_const 0

theorem common_plus (h : OneMap.Renorm Y (origin D)) (L' : Selection (carry D) → Mixture) :
    ∃ (c : ℂ) (V : Label), c ≠ 0 ∧ V.1 = c • classicalZero.mkQ Xi.plusRaw ∧
      Xi.PlusExact (magnetic D Y L') V ∧
      ∀ s : Selection (carry D), Xi.PlusInA (magnetic D Y L') s V ∧
        ∀ q e, Xi.PlusInP (magnetic D Y L') s q e V := by
  obtain ⟨c,hc,V,hv,he⟩ := (magnetic_renorm h L').plus
  exact ⟨c,V,hc,hv,he,fun s => ⟨plus_in_A he rfl s,plus_in_P he s⟩⟩

#print axioms PositiveMass.plus_everywhere
#print axioms PositiveMass.plus_in_A
#print axioms PositiveMass.plus_in_P
#print axioms PositiveMass.common_plus

end PositiveMass
end
