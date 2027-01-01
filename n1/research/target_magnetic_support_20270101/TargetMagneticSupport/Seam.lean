import TargetMagneticSupport.Quaternion

/-! A representative with one unit of centre flux on the actual fine plaquettes. -/

namespace TargetMagneticSupport
open MeasureTheory Filter Paper TargetReconstruction
open scoped Topology
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator
variable {N : ℕ+}

def lift (i : Fin 4) : SU2 := if i = 0 then g else if i = 1 then h else 1

def seamAt (b : Lattice N) : GaugeField N :=
  fun e => if e.1 e.2 = b e.2 then lift e.2 else 1

def sample (N : ℕ+) : GaugeField (N*2) := seamAt 0

theorem across (b x : Lattice N) {i j : Fin 4} (s : i ≠ j) :
    seamAt b (x+unitStep i, j) = seamAt b (x,j) := by
  simp only [seamAt,Pi.add_apply,step_other s,add_zero]

theorem corner (x : Lattice N) {i j : Fin 4} (s : i < j) :
    fluxSign x i j * plaquette (seamAt 0) x i j = 1 := by
  rw [plaquette,across _ _ s.ne,across _ _ s.ne.symm,← mul_assoc]
  apply mul_inv_eq_one.mpr
  by_cases a : x i = 0
  · by_cases b : x j = 0
    · by_cases c : i = 0
      · subst i
        by_cases e : j = 1
        · subst j
          simpa [fluxSign,seamAt,lift,a,b] using anti
        · have t : j ≠ 0 := s.ne.symm
          simp [fluxSign,seamAt,lift,a,b,e,t]
      · have t : j ≠ 0 := by omega
        have u : j ≠ 1 := by omega
        simp [fluxSign,seamAt,lift,c,t,u]
    · have t : ¬ (i = 0 ∧ j = 1 ∧ x 0 = 0 ∧ x 1 = 0) := by
        rintro ⟨rfl,rfl,_,h'⟩
        exact b h'
      simp [fluxSign,seamAt,t,b]
  · have t : ¬ (i = 0 ∧ j = 1 ∧ x 0 = 0 ∧ x 1 = 0) := by
      rintro ⟨rfl,rfl,h',_⟩
      exact a h'
    simp [fluxSign,seamAt,t,a]

end
end TargetMagneticSupport

#print axioms TargetMagneticSupport.lift
#print axioms TargetMagneticSupport.seamAt
#print axioms TargetMagneticSupport.sample
#print axioms TargetMagneticSupport.across
#print axioms TargetMagneticSupport.corner
