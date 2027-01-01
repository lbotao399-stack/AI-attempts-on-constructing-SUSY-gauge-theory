import ChargeLimit.ModeRadius

/-! Signed translation of a plane wave at an arbitrary antiperiodic cut, including period one. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Dispersion

variable {N : ℕ+} {cut : Lattice N} {z : Phase} {u : Component N → ℂ} {i : Fin 4}

def Anti (N : ℕ+) (z : Phase) := ∀ i, z i ^ N.val = -1

def wave (cut : Lattice N) (z : Phase) (x : Lattice N) : ℂ :=
  ∏ i, z i ^ (x i - cut i - 1).val

lemma phase_step {n : ℕ} [NeZero n] (t c : ZMod n) (w : ℂ) (hw : w ^ n = -1) :
    (if t = c then (-1:ℂ) else 1) * w ^ (t + 1 - c - 1).val =
      w * w ^ (t - c - 1).val := by
  let d := (t - c - 1).val
  have he : ((d+1:ℕ) : ZMod n) = t-c := by
    rw [Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val,sub_add_cancel]
  have hn : d < n := ZMod.val_lt _
  rw [show t + 1 - c - 1 = t-c by abel,← pow_succ']
  by_cases ht : t = c
  · have eq : d+1 = n := by
      by_contra h
      have hv := ZMod.val_natCast_of_lt (show d+1 < n by omega)
      rw [he,ht,sub_self,ZMod.val_zero] at hv
      omega
    rw [if_pos ht,eq,hw,ht,sub_self,ZMod.val_zero,pow_zero,mul_one]
  have hl : d+1 < n := by
    by_contra h
    rw [show d+1=n by omega,ZMod.natCast_self] at he
    exact ht (sub_eq_zero.mp he.symm)
  have hv := ZMod.val_natCast_of_lt hl
  rw [he] at hv
  rw [if_neg ht,one_mul,hv]

theorem Anti.step (h : Anti N z) (cut x : Lattice N) (i : Fin 4) :
    (if x i = cut i then (-1:ℂ) else 1) * wave cut z (x+unitStep i) =
      z i * wave cut z x := by
  unfold wave
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j => z j ^ (x j - cut j - 1).val) (Finset.mem_univ i),
    Pi.add_apply,step_self,← mul_assoc,phase_step _ _ _ (h i),← mul_assoc]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by
    rw [Pi.add_apply,step_other (Finset.mem_erase.mp hj).1.symm,add_zero]

lemma wave_origin (cut : Lattice N) (z : Phase) :
    wave cut z (cut + 1) = 1 := by
  simp [wave]

end ChargeLimit.Dispersion
