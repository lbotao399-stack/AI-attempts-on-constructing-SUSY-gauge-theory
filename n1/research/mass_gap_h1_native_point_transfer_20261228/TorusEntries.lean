import D4Bridge.SpinFrequency

/-! Restriction of each spin monomial to the genuine complex diagonal gives one Laurent weight or the zero function. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate Classical

def torusSign (i : Fin 2) : ℤ := if i = 0 then 1 else -1

def torusSpin (t : ℂ) : Module.End ℂ WeylPair :=
  spinColumn fun i => t ^ torusSign i • spinUnit i

theorem torus_spin (t : ℂ) (i : Fin 2) :
    torusSpin t (spinUnit i) = t ^ torusSign i • spinUnit i :=
  spinColumn_unit _ _

theorem torus_unit {t : ℂ} (h : t ≠ 0) : unitSpin (torusSpin t) := by
  simp only [unitSpin,torus_spin]
  simp [torusSign,spinUnit,Pi.single_apply,h]

theorem torus_entry (x : SpinEntry) :
    ∃ (a b : ℤ) (c : ℂ), ∀ z, spinEntry (torusSpin z) x = torusWeight a b z * c := by
  obtain ⟨d,i,j⟩ := x
  have e : conj (spinUnit i) = spinUnit i := by
    ext k
    simp [spinUnit,Pi.single_apply]
  cases d
  · exact ⟨torusSign i,0,spinUnit i j,fun z => by simp [spinEntry,torus_spin,torusWeight]⟩
  · exact ⟨0,torusSign i,conj (spinUnit i j),fun z => by
      simp [spinEntry,dottedMap,e,torus_spin,torusWeight]⟩

theorem torus_monomial (x : List SpinEntry) :
    ∃ (a b : ℤ) (c : ℂ), ∀ z, z ≠ 0 → spinMonomial (torusSpin z) x = torusWeight a b z * c := by
  induction x with
  | nil => exact ⟨0,0,1,fun z _ => by simp [spinMonomial,torusWeight]⟩
  | cons i w ih =>
    obtain ⟨a,b,c,h⟩ := torus_entry i
    obtain ⟨p,q,r,k⟩ := ih
    refine ⟨a+p,b+q,c*r,fun z hz => ?_⟩
    have he : conj z ≠ 0 := by simpa using hz
    change spinEntry _ i * spinMonomial _ w = _
    rw [h,k _ hz]
    simp only [torusWeight,zpow_add₀ hz,zpow_add₀ he]
    ring

#print axioms XuGap.NativeSchwartz.torusSign
#print axioms XuGap.NativeSchwartz.torusSpin
#print axioms XuGap.NativeSchwartz.torus_spin
#print axioms XuGap.NativeSchwartz.torus_unit
#print axioms XuGap.NativeSchwartz.torus_entry
#print axioms XuGap.NativeSchwartz.torus_monomial
end XuGap.NativeSchwartz
