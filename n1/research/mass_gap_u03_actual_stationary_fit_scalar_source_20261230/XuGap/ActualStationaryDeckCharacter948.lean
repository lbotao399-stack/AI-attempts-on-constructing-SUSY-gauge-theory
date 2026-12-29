import XuGap.ActualStationaryAPNativeDefect948

/-! Genuine complex characters of the integer winding lattice.
These are the Bloch characters required by a repeated cover, not
new gauge links. Unit modulus is sufficient for curvature and
Hermitian weighted sign estimates; quaternionic reality is not
claimed in a general single complex Bloch block. -/
noncomputable section
namespace XuGap.ActualStationaryDeckCharacter948
open scoped BigOperators Matrix
open XuGap.ActualNativeHaarWeights XuGap.ActualNativeTorusWeight
open XuGap.ActualStationaryAPSpinCocycle948
variable {n:ℕ} [NeZero n]

def phase (q:Fin 4→ℂ) (x:Site n) (r:Index):ℂ:=∏ i,q i^(wind x r i)

omit [NeZero n] in theorem phase_norm (q:Fin 4→ℂ) (hq:∀i,‖q i‖=1)
    (x:Site n) (r:Index):‖phase q x r‖=1:=by
  simp [phase,norm_prod,norm_zpow,hq]

theorem phase_add (q:Fin 4→ℂ) (hq:∀i,q i≠0) (x:Site n) (r s:Index):
    phase q x (r+s)=phase q x r*phase q (torusShift n x r) s:=by
  unfold phase
  rw [←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [wind_add,zpow_add₀ (hq i)]

theorem phase_zero (q:Fin 4→ℂ) (x:Site n):phase q x 0=1:=by simp [phase,wind_zero]

theorem phase_reverse (q:Fin 4→ℂ) (hq:∀i,q i≠0) (x:Site n) (r:Index):
    phase q x r*phase q (torusShift n x r) (-r)=1:=by
  rw [←phase_add q hq,add_neg_cancel,phase_zero]

theorem phase_reverse_star (q:Fin 4→ℂ) (hq:∀i,‖q i‖=1) (x:Site n) (r:Index):
    star (phase q x r)=phase q (torusShift n x r) (-r):=by
  have h0:∀i,q i≠0:=fun i=>norm_ne_zero_iff.mp (by rw [hq];norm_num)
  apply mul_left_cancel₀ (norm_ne_zero_iff.mp (by rw [phase_norm q hq];norm_num):phase q x r≠0)
  rw [phase_reverse q h0,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,phase_norm q hq]
  norm_num

end XuGap.ActualStationaryDeckCharacter948
end
#print axioms XuGap.ActualStationaryDeckCharacter948.phase_norm
#print axioms XuGap.ActualStationaryDeckCharacter948.phase_add
#print axioms XuGap.ActualStationaryDeckCharacter948.phase_reverse_star
