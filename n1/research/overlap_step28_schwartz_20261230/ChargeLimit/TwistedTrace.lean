import ChargeLimit.DisjointWords

/-! A sign check for the article's definition of partial Berezin
integration. Moving its left multiplier through the trace introduces
the parity automorphism when the number of generators is even. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Finite
variable {n : Type} [Fintype n] [DecidableEq n]

def involution (n : Type) [Fintype n] [DecidableEq n] : Grass n →ₐ[ℂ] Grass n :=
  Paper.subst (-1 : Matrix n n ℂ)

lemma involution_gen (p : n) : involution n (gen p) = -gen p := by
  rw [involution,subst_gen]
  simp [Matrix.one_apply]

lemma berezin_involution (he : Even (Fintype.card n)) (X : Grass n) :
    berezinOn (involution n X) = berezinOn X := by
  rw [involution,berezin_subst,det_neg,det_one,he.neg_one_pow,one_mul,one_mul]

theorem trace_letter (he : Even (Fintype.card n)) (p : n) (Y : Grass n) :
    berezinOn (gen p * Y) = berezinOn (Y * involution n (gen p)) := by
  rw [← berezin_involution he (gen p * Y),map_mul (involution n),involution_gen,neg_mul,
    mul_neg,← show Y * gen p = gen p * involution n Y from swap_involute Y p]

theorem trace_move (he : Even (Fintype.card n)) (X Y : Grass n) :
    berezinOn (X * Y) = berezinOn (Y * involution n X) := by
  induction X using grass_induction generalizing Y with
  | one => simp
  | add u v hu hv => rw [add_mul,map_add,hu,hv,map_add (involution n),mul_add,map_add]
  | smul z u hu => rw [smul_mul_assoc,map_smul,hu,map_smul (involution n),mul_smul_comm,map_smul]
  | mul u p hu =>
    rw [mul_assoc,hu, mul_assoc,trace_letter he p,map_mul (involution n),mul_assoc]

variable {N : ℕ+}

lemma even_components (N : ℕ+) : Even (Fintype.card (Component N)) := by
  simp only [Component,Fintype.card_prod,Fintype.card_fin]
  exact (show Even (4*3:ℕ) by decide).mul_left _

lemma even_double (N : ℕ+) : Even (Fintype.card (Component N ⊕ Component N)) := by
  rw [Fintype.card_sum]
  exact (even_components N).add (even_components N)

lemma involution_physical (X : Grassmann N) :
    involution _ (physical N X) = physical N (flip N X) := by
  unfold involution physical flip
  rw [subst_comp,subst_comp,Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_one,Matrix.one_mul]

lemma flip_move (X Y : Grassmann N) : berezin (X * flip N Y) = berezin (flip N X * Y) := by
  rw [← flip_berezin (X * flip N Y),map_mul (flip N),flip_twice]

end ChargeLimit.Finite
