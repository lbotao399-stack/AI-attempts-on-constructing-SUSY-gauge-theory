import TargetReconstruction.Statements.AuxiliarySplit
import Paper.Average

namespace TargetReconstruction.Step05.Halves
open Paper Matrix
open scoped ComplexConjugate
noncomputable section
variable {N : ℕ+} {θ : Grassmann N → Grassmann N}

/-- Sites in the closed past, including the seam. -/
def past (x : Paper.Lattice N) : Prop := N.val / 2 ≤ (x 3).val

lemma past_iff (x : Paper.Lattice N) :
    past x ↔ (x 3).valMinAbs < 0 ∨ x 3 = ((N.val/2 : ℕ) : ZMod N.val) := by
  have h := N.pos
  rw [past, ← not_le, ZMod.valMinAbs_nonneg_iff, ← (ZMod.val_injective N.val).eq_iff,
    ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  omega

lemma reflect_twice (x : Paper.Lattice N) : mirrorGluinoSite (mirrorGluinoSite x) = x := by
  funext i
  by_cases h : i = 3
  · subst i
    simp [mirrorGluinoSite]
  · simp [mirrorGluinoSite, h]

lemma exchange (h : Even N.val) (x : Paper.Lattice N) :
    past (mirrorGluinoSite x) ↔ ¬past x := by
  have lt := (x 3).val_lt
  have e : -1 - x 3 = ((N.val - 1 - (x 3).val : ℕ) : ZMod N.val) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one,
      zero_sub, ZMod.natCast_zmod_val]
  simp only [past, mirrorGluinoSite, Function.update_self, e, ZMod.val_natCast,
    Nat.mod_eq_of_lt (show N.val - 1 - (x 3).val < N.val by omega)]
  obtain ⟨k,hk⟩ := h
  omega

lemma mem_half {x : Paper.Lattice N} (hx : past x) (α : Fin 4) (a : Fin 3) :
    gen (x,α,a) ∈ halfSites N :=
  Algebra.subset_adjoin ⟨x,α,a,(past_iff x).mp hx,rfl⟩

/-- The spin part of the reflection is a signed reversal. -/
def S : Matrix (Fin 4) (Fin 4) ℂ := -(chargeConj * gamma 3)

def sign (α : Fin 4) : ℝ := ![-1,1,1,-1] α

lemma sign_ne (α : Fin 4) : sign α ≠ 0 := by
  fin_cases α <;> norm_num [sign]

lemma S_apply (β α : Fin 4) : S β α = if β = α.rev then (sign α : ℂ) else 0 := by
  rw [S, Matrix.neg_apply, Matrix.mul_apply,
    show gamma 3 = !![0,0,1,0; 0,0,0,1; 1,0,0,0; 0,1,0,0] from rfl]
  fin_cases β <;> fin_cases α <;>
    simp [chargeConj, sign, Fin.rev, Fin.sum_univ_succ]

def reflect (p : Component N) : Component N :=
  (mirrorGluinoSite p.1, p.2.1.rev, p.2.2)

lemma reflect_involutive : Function.Involutive (reflect (N := N)) := by
  intro p
  simp [reflect, reflect_twice]

lemma mirror_gen (h : IsMirror θ) (p : Component N) :
    θ (gen p) = (sign p.2.1 : ℂ) • gen (reflect p) := by
  rcases p with ⟨x,α,a⟩
  change θ (gluino (x,α,a)) = _
  rw [h.gluino]
  change ∑ β, S β α • gluino (mirrorGluinoSite x,β,a) = _
  simp only [S_apply, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rfl

lemma mirror_sum (h : IsMirror θ) {ι : Type} (f : ι → Grassmann N) (s : Finset ι) :
    θ (∑ i ∈ s, f i) = ∑ i ∈ s, θ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h.smul 0 1
  | insert p s hp ih => rw [Finset.sum_insert hp, Finset.sum_insert hp, h.add, ih]

open CliffordAlgebra
variable {n : Type} [Fintype n] [DecidableEq n]

omit [Fintype n] in
lemma involute_gen (p : n) : involute (gen p) = -gen p := involute_ι _

lemma even_central {x : Grass n} (hx : involute x = x) : x ∈ Central n := by
  apply central_of_even
  refine Eq.trans ?_ hx
  clear hx
  induction x using grass_induction with
  | one => rw [map_one, map_one]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | smul c x hx => rw [map_smul, map_smul, hx]
  | mul x p hx =>
    rw [map_mul, map_mul, hx, involute_gen, subst_gen]
    simp [Matrix.one_apply]

lemma mirror_involute (h : IsMirror θ) (x : Grassmann N) :
    involute (θ x) = θ (involute x) := by
  induction x using grass_induction with
  | one => rw [h.one, map_one, h.one]
  | add x y hx hy => rw [h.add, map_add, map_add, h.add, hx, hy]
  | smul c x hx => rw [h.smul, map_smul, map_smul, h.smul, hx]
  | mul x p hx =>
    have neg (z : Grassmann N) : θ (-z) = -θ z := by simpa using h.smul (-1) z
    rw [h.mul, map_mul, map_mul, h.mul, involute_gen, neg, mirror_gen h, map_smul,
      involute_gen, smul_neg, hx]

/-- A Gram summand of either parity commutes with every element. -/
lemma pair_central (h : IsMirror θ) {s : ℤˣ} {x y : Grassmann N}
    (hx : OfParity s x) (hy : OfParity s y) : θ x * y ∈ Central (Component N) := by
  apply even_central
  unfold OfParity at hx hy
  rw [map_mul, mirror_involute h, hx, hy, h.smul, smul_mul_smul_comm, map_intCast,
    ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
  simp

end
end TargetReconstruction.Step05.Halves
