import CapturePair

/-!
# Choice of the connection and the probe frequency before the transport constant
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Matrix Module Submodule
open XuGap.ActualFiniteSU2OverlapU01 (Slot Op Config Site)
open XuGap.ActualMagneticGraphBound XuGap.ActualMagneticGraphClosure
variable {n K : ℕ} [NeZero n] {U : Config n} {ε δ B C D t : ℝ}

structure Selection where
  C : ℝ
  D : ℝ
  ε : ℝ
  J : ℝ
  N : ℕ
  hC : 0 < C
  hD : 0 < D
  hJ : 0 < J
  edges : linkPrice C
  words : pathPrice D
  shift : smallShift ε ((1+D*C)*ε)
  controls : ∀ (n : ℕ) [NeZero n], N ≤ n → ∀ (k K : ℕ), n=4*k*K → J ≤ K →
    ∀ F : Op n, (∀ u ∈ missing F, ‖u - ((trialPlus n).orthogonalProjection u : Fields n)‖ ≤
      1/128*‖u‖) → captures F K

theorem choice_exists : Nonempty Selection := by
  obtain ⟨C,hc,c⟩ := uniform_link_price
  obtain ⟨D,hd,d⟩ := uniform_price
  obtain ⟨ε,hs⟩ := shift_possible (1+D*C) (by positivity)
  obtain ⟨N,J,hj,q⟩ := controlled_profiles
  exact ⟨⟨C,D,ε,12*J,N,hc,hd,by positivity,c,d,hs,q⟩⟩

theorem power_frequency (s : Selection) : ∃ j : ℕ, s.J ≤ ((3^j:ℕ):ℝ) := by
  obtain ⟨j,h⟩ := pow_unbounded_of_one_lt s.J (by norm_num : (1:ℝ)<3)
  exact ⟨j,by exact_mod_cast h.le⟩

def responseDelay (s : Selection) (B : ℝ) :=
  (response_delay (2*B+s.D) s.ε s.shift.1).choose

def ready (s : Selection) (B : ℝ) (n K : ℕ) : Prop :=
  s.J ≤ K ∧ (∃ k : ℕ, n = 4*k*K) ∧
  s.N ≤ n ∧ responseDelay s B ≤ n ∧ delay 0 s.ε < n ∧
  2*|2*B+s.D|/s.ε ≤ n ∧ timeForOrbit n

theorem ready_after (s : Selection) (B : ℝ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (k K : ℕ), n=4*k*K → s.J ≤ K → ready s B n K := by
  obtain ⟨a,d⟩ := exists_nat_gt (delay 0 s.ε)
  obtain ⟨b,e⟩ := exists_nat_gt (2*|2*B+s.D|/s.ε)
  obtain ⟨c,r⟩ := orbit_time
  refine ⟨s.N+responseDelay s B+a+b+c,?_⟩
  intro n h k K side j
  exact ⟨j,⟨k,side⟩,by omega,by omega,d.trans_le (Nat.cast_le.mpr (by omega)),
    e.le.trans (Nat.cast_le.mpr (by omega)),r n (by omega)⟩

theorem original_sizes (s : Selection) (B : ℝ) (j : ℕ) (hj : s.J ≤ ((3^j:ℕ):ℝ)) :
    ∃ L : ℕ, ∀ i l : ℕ, L ≤ l → ready s B (32*3^i*3^l) (3^j) := by
  obtain ⟨N,h⟩ := ready_after s B
  obtain ⟨a,d⟩ := pow_unbounded_of_one_lt N (by decide : 1<(3:ℕ))
  refine ⟨max a j,?_⟩
  intro i l ge
  have t : j ≤ l := by omega
  have p : 3^a ≤ (3:ℕ)^l := Nat.pow_le_pow_right (by decide) (by omega)
  have q : N ≤ 32*3^i*3^l := d.le.trans (p.trans (Nat.le_mul_of_pos_left _ (by positivity)))
  apply h _ q (8*3^i*3^(l-j)) _ _ hj
  rw [mul_assoc 4, mul_assoc (8*3^i), ←pow_add, Nat.sub_add_cancel t]
  ring

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.choice_exists
#print axioms XuGap.MagneticGrid.power_frequency
#print axioms XuGap.MagneticGrid.ready_after
#print axioms XuGap.MagneticGrid.original_sizes
