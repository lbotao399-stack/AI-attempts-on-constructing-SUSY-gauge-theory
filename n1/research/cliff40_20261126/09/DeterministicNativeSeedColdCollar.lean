import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace DeterministicNativeSeedColdCollar

theorem shell_margin (dUS dVS dUV B reach : ℕ)
    (htri : dUS ≤ dUV + dVS) (hfree : 12*B+reach+4 < dUS)
    (hread : dUV ≤ reach) : 10*B+1 < dVS := by omega

theorem radius_bound (B R : ℕ) (h : R+4 ≤ 2*B) :
    12*B+R+4 ≤ 14*B := by omega

theorem halo_containment (B halo rw rb : ℕ)
    (hB : 1 ≤ B) (hh : 500 ≤ halo)
    (hw : rw ≤ 20*B) (hb : rb ≤ 70*B) :
    rw+rb+1 ≤ halo*B := by
  have hmul : 500*B ≤ halo*B := Nat.mul_le_mul_right B hh
  omega

theorem centered_cut (a e R : ℝ)
    (he : 0 < e) (hR : 0 ≤ R)
    (ha : |a| ≤ e*R/4) :
    0 ≤ R/2 ∧ -R-a/e ≤ -R/2 ∧ R/2 ≤ R-a/e := by
  have hlow := (abs_le.mp ha).1
  have hhigh := (abs_le.mp ha).2
  have h₁ : -R/4 ≤ a/e := (le_div_iff₀ he).2 (by nlinarith)
  have h₂ : a/e ≤ R/4 := (div_le_iff₀ he).2 (by nlinarith)
  exact ⟨by linarith,by linarith,by linarith⟩

theorem raw_cut (a e R : ℝ) (he : 0 < e) (hR : 0 ≤ R)
    (h : |a| ≤ e*R/4) : |a| ≤ e*R := by nlinarith

theorem held_cut_identity {K : Type*} [CommRing K]
    (w p i g : K) (hi : w*i=w) (hg : g*w=w) :
    w*p=g*(i*w*p) := by calc
  w*p = (g*w)*p := by rw [hg]
  _ = g*(i*w*p) := by rw [mul_comm i w,hi]; ring

theorem separated_marks {K : Type*} [CommRing K] (x y : K) (h : x*y=0) :
    (1+x)*(1+y) = 1+x+y := by
  calc
    (1+x)*(1+y) = 1+x+y+x*y := by ring
    _ = _ := by rw [h,add_zero]

end DeterministicNativeSeedColdCollar

#print axioms DeterministicNativeSeedColdCollar.shell_margin
#print axioms DeterministicNativeSeedColdCollar.radius_bound
#print axioms DeterministicNativeSeedColdCollar.halo_containment
#print axioms DeterministicNativeSeedColdCollar.centered_cut
#print axioms DeterministicNativeSeedColdCollar.raw_cut
#print axioms DeterministicNativeSeedColdCollar.held_cut_identity
#print axioms DeterministicNativeSeedColdCollar.separated_marks
