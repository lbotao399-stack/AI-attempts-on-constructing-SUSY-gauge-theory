import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace NativeMajoritySeedPuncture
noncomputable section

def m (h : ℝ) := max h (1-h)
def major (h : ℝ) : Bool := decide (h < 1/2)
def w (h : ℝ) (b : Bool) := if b then 1-h else h
def mult (h : ℝ) (b : Bool) := if b=major h then (m h)⁻¹ else 0

theorem floor (h : ℝ) : 1/2 ≤ m h := by
  have ha := le_max_left h (1-h)
  have hb := le_max_right h (1-h)
  unfold m; linarith

theorem m_major (h : ℝ) : w h (major h)=m h := by
  unfold w major m
  split
  · rename_i e
    have hh : h < 1/2 := by simpa using e
    exact (max_eq_right (by linarith)).symm
  · rename_i e
    have hh : ¬ h < 1/2 := by simpa using e
    exact (max_eq_left (by linarith)).symm

theorem exact_bit (h : ℝ) (b : Bool) :
    w h b * mult h b = if b=major h then 1 else 0 := by
  unfold mult
  split
  · rename_i hb
    rw [hb,m_major]
    exact mul_inv_cancel₀ (by have := floor h; positivity)
  · ring

theorem default_one : mult 1 false = 1 := by
  unfold mult major m; norm_num

theorem grouped (d v : ℝ) :
    (1+d)*(1+v)=1+(d+v+d*v) := by ring

theorem grouped_zero (d v : ℝ) (hd : d=0) (hv : v=0) :
    d+v+d*v=0 := by simp [hd,hv]

theorem empty_required {ι f : Type*} [DecidableEq f]
    (l : Finset ι) (inv : ι→Finset f)
    (hne : ∀ i∈l,(inv i).Nonempty)
    (hz : l.biUnion inv=∅) : l=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  obtain ⟨x,hx⟩ := hne i hi
  have hh : x ∈ l.biUnion inv := Finset.mem_biUnion.mpr ⟨i,hi,hx⟩
  simpa [hz] using hh

end
end NativeMajoritySeedPuncture

#print axioms NativeMajoritySeedPuncture.floor
#print axioms NativeMajoritySeedPuncture.m_major
#print axioms NativeMajoritySeedPuncture.exact_bit
#print axioms NativeMajoritySeedPuncture.default_one
#print axioms NativeMajoritySeedPuncture.grouped
#print axioms NativeMajoritySeedPuncture.grouped_zero
#print axioms NativeMajoritySeedPuncture.empty_required
