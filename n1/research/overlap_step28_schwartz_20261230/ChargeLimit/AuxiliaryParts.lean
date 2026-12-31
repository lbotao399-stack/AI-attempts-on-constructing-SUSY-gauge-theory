import ChargeLimit.BareWords

/-! Removing one auxiliary spinor and contracting a second at the
same site. Other insertions use different sites, but a physical
right factor may be arbitrary. -/
noncomputable section
open Paper
namespace ChargeLimit.Finite
variable {N : ℕ+} {x : Lattice N} {Y : Double N}

def Parts (J : Double N →ₗ[ℂ] ℂ) : Prop :=
  ∀ (Y : Double N) (q : Component N),
    J (Y * aux q) = ∑ r, onSpin chargeConj q r * J (deriv (Sum.inl r) Y)

variable {J : Double N →ₗ[ℂ] ℂ} {p q : Component N}

lemma flip_twice (X : Grassmann N) : flip N (flip N X) = X := by
  unfold flip
  rw [subst_comp,neg_mul_neg,Matrix.one_mul,subst_one]

lemma move_pair (p q : Component N) (A : Grassmann N) :
    (aux p * aux q) * physical N A = physical N A * (aux p * aux q) := by
  rw [mul_assoc,move_aux,← mul_assoc,move_aux,flip_twice,mul_assoc]

lemma vanish_off {q r : Component N} (hr : r.1 ≠ q.1) :
    onSpin chargeConj q r = 0 := by simp [onSpin,Ne.symm hr]

theorem Parts.zero (h : Parts J) (ha : Apart x Y) (hq : q.1 = x) :
    J (Y * aux q) = 0 := by
  rw [h]
  refine Finset.sum_eq_zero fun r _ => ?_
  by_cases hr : r.1 = x
  · rw [ha r hr,map_zero,mul_zero]
  rw [vanish_off (hq.symm ▸ hr : r.1 ≠ q.1),zero_mul]

theorem Parts.pair (h : Parts J) (ha : Apart x Y) (hq : q.1 = x) (p : Component N) :
    J (Y * aux p * aux q) = onSpin chargeConj q p * J Y := by
  rw [h,Finset.sum_eq_single p]
  · by_cases he : p.1 = x
    · rw [aux,deriv_gen,if_pos rfl,ha p he,zero_mul,sub_zero]
    rw [vanish_off (hq.symm ▸ he : p.1 ≠ q.1),zero_mul,zero_mul]
  · intro r _ hr
    by_cases hs : r.1 = x
    · rw [aux,deriv_gen,if_neg (fun he => hr (Sum.inl.inj he)),ha r hs,zero_mul,
        sub_zero,map_zero,mul_zero]
    rw [vanish_off (hq.symm ▸ hs : r.1 ≠ q.1),zero_mul]
  · exact fun hn => absurd (Finset.mem_univ p) hn

theorem Parts.remove (h : Parts J) (ha : Apart x Y) (hq : q.1 = x) (A : Grassmann N) :
    J (Y * aux q * physical N A) = 0 := by
  rw [mul_assoc,move_aux,← mul_assoc]
  exact h.zero (ha.physical _) hq

theorem Parts.single (h : Parts J) (ha : Apart x Y) (hp : p.1 = x) (A : Grassmann N) :
    J (Y * shiftedField N (gluino p) * physical N A) =
      J (Y * physical N (gluino p) * physical N A) := by
  rw [shifted_gen,physical_gen,mul_add,add_mul,map_add,h.remove ha hp,zero_add]

theorem Parts.double (h : Parts J) (ha : Apart x Y) (hp : p.1 = x) (hq : q.1 = x)
    (A : Grassmann N) :
    J (Y * shiftedField N (gluino p * gluino q) * physical N A) =
      J (Y * physical N (gluino p * gluino q) * physical N A) +
        onSpin chargeConj q p * J (Y * physical N A) := by
  have hz : J (Y * (aux p * realGen q) * physical N A) = 0 := by
    rw [show aux p * realGen q = -(realGen q * aux p) from gen_swap _ _,
      mul_neg,neg_mul,map_neg,← mul_assoc,h.remove (ha.real q) hp,neg_zero]
  have hb : J (Y * (aux p * aux q) * physical N A) =
      onSpin chargeConj q p * J (Y * physical N A) := by
    rw [mul_assoc,move_pair,← mul_assoc,← mul_assoc,h.pair (ha.physical A) hq]
  rw [map_mul (shiftedField N),map_mul (physical N),shifted_gen,shifted_gen,physical_gen,physical_gen,add_mul,mul_add,
    mul_add]
  simp only [mul_add,add_mul,map_add,hb,hz]
  rw [← mul_assoc Y (realGen p) (aux q),h.remove (ha.real p) hq]
  ring

end ChargeLimit.Finite
