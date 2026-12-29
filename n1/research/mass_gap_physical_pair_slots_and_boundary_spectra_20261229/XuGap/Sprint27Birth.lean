import XuGap.Sprint27OrderedSource
import Mathlib.Tactic.Ring

/-!
# Birth of ordinary measured sources and survival of their mixed contractions

The measured linear part and the independently born noise are inserted
before the auxiliary column. The fine polynomial need not be Gaussian.
-/

noncomputable section
namespace XuGap.Sprint27
open ExteriorAlgebra
variable {T V W : Type} [AddCommGroup T] [Module ℂ T] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

/-- The fine variable occurs both in its original slots and in the measured
rows. Expanding this single substitution forms all mixed terms. -/
def joint (A : V →ₗ[ℂ] T) (N : List (PairData T)) (p : Grass V) : Grass (T × V) :=
  map (LinearMap.inl ℂ T V) (contact N) * map (A.prod LinearMap.id) p

def measured (A : V →ₗ[ℂ] T) (N : List (PairData T)) (p : Grass V) : Grass T :=
  contact N * map A p

theorem joint_original (A : V →ₗ[ℂ] T) (N : List (PairData T)) (p : Grass V) :
    map (fstTag T V) (joint A N p) = measured A N p := by
  have h : (fstTag T V).comp (LinearMap.inl ℂ T V) = LinearMap.id := rfl
  rw [joint, map_mul, ← AlgHom.comp_apply, map_comp_map, h, map_id, AlgHom.id_apply,
    ← AlgHom.comp_apply, map_comp_map]
  rfl

theorem measured_return (J : List (Module.Dual ℂ T)) (A : V →ₗ[ℂ] T)
    (N : List (PairData T)) (L : List (PairData V)) (B : V →ₗ[ℂ] W) (p : Grass V) :
    coeff [] (extract J (reset L B (joint A N p))) = coeff J (measured A N p) := by
  rw [empty_return, joint_original]

theorem one_letter (d : Module.Dual ℂ V) (v : V) (p : Grass V) :
    coeff [d] (ι ℂ v * p) = d v * coeff [] p := by
  rw [coeff_cons, cut_letter, ← reader_eq, map_sub, reader_eq, reader_eq,
    coeff_nil_letter, sub_zero, coeff_smul]

theorem two_letter (d e : Module.Dual ℂ V) (v : V) (p : Grass V) :
    coeff [d,e] (ι ℂ v * p) = d v * coeff [e] p - e v * coeff [d] p := by
  rw [coeff_cons, cut_letter, ← reader_eq, map_sub, reader_eq, reader_eq,
    coeff_smul, one_letter, ← coeff_cons]

theorem single_contact (d : Module.Dual ℂ V) (L : List (PairData V)) (p : Grass V) :
    coeff [d] (contact L * p) = coeff [d] p := by
  induction L with
  | nil => simp [contact]
  | cons b L ih =>
    rw [show contact (b :: L) = factor b * contact L by simp [contact], mul_assoc,
      factor, add_mul, one_mul, smul_mul_assoc, mul_assoc, coeff_add, coeff_smul,
      one_letter, coeff_nil_letter, mul_zero, mul_zero, add_zero, ih]

/-- Antisymmetrization is in source order. -/
def wedgeRead (d e : Module.Dual ℂ V) (b : PairData V) : ℂ :=
  b.1 * (d b.2.1 * e b.2.2 - e b.2.1 * d b.2.2)

theorem double_contact (d e : Module.Dual ℂ V) (L : List (PairData V)) (p : Grass V) :
    coeff [d,e] (contact L * p) = coeff [d,e] p +
      (L.map (wedgeRead d e)).sum * coeff [] p := by
  induction L with
  | nil => simp [contact]
  | cons b L ih =>
    have h : coeff [] (contact L * p) = coeff [] p := by
      change algebraMapInv (contact L * p) = algebraMapInv p
      rw [map_mul, empty_contact, one_mul]
    rw [show contact (b :: L) = factor b * contact L by simp [contact], mul_assoc,
      factor, add_mul, one_mul, smul_mul_assoc, mul_assoc, coeff_add, coeff_smul,
      two_letter, one_letter, one_letter, h, ih, List.map_cons, List.sum_cons, wedgeRead]
    ring

/-- Reading one old tag and one remaining variable gives the *mixed* fine
coefficient. Neither the purely measured noise nor the residual contact
can contribute to this bidegree. -/
theorem mixed_survives (t : Module.Dual ℂ T) (d : Module.Dual ℂ W)
    (A : V →ₗ[ℂ] T) (N : List (PairData T)) (L : List (PairData V))
    (B : V →ₗ[ℂ] W) (p : Grass V) :
    coeff [d] (extract [t] (reset L B (joint A N p))) = coeff [t.comp A,d.comp B] p := by
  rw [move_tags, coeff_map, List.map_singleton, single_contact, extract, coeff_map,
    List.map_singleton]
  let a := t.comp (fstTag T V)
  let b := (d.comp B).comp (LinearMap.snd ℂ T V)
  change coeff [a,b] (joint A N p) = _
  have z (u : T) : b (LinearMap.inl ℂ T V u) = 0 := by
    change d (B 0) = 0
    rw [map_zero, map_zero]
  have h (q : Grass (T × V)) :
      coeff [a,b] (map (LinearMap.inl ℂ T V) (contact N) * q) = coeff [a,b] q := by
    induction N with
    | nil => simp [contact]
    | cons r N ih =>
      rw [show contact (r :: N) = factor r * contact N by simp [contact], map_mul,
        mul_assoc, factor, map_add, map_one, map_smul, map_mul, map_apply_ι, map_apply_ι,
        add_mul, one_mul, smul_mul_assoc, mul_assoc, coeff_add, coeff_smul, two_letter,
        one_letter, one_letter, z, z, zero_mul, mul_zero, zero_mul, sub_zero, mul_zero,
        add_zero, ih]
  rw [joint, h, coeff_map]
  rfl

/-- Two measured tags, including the noise born at any common earlier level. -/
theorem measured_two (d e : Module.Dual ℂ T) (A : V →ₗ[ℂ] T) (N : List (PairData T))
    (L : List (PairData V)) (B : V →ₗ[ℂ] W) (p : Grass V) :
    coeff [] (extract [d,e] (reset L B (joint A N p))) =
      coeff [d.comp A,e.comp A] p + (N.map (wedgeRead d e)).sum * coeff [] p := by
  rw [measured_return, measured, double_contact, coeff_map, coeff_map]
  rfl

end XuGap.Sprint27
end

#print axioms XuGap.Sprint27.joint_original
#print axioms XuGap.Sprint27.measured_return
#print axioms XuGap.Sprint27.one_letter
#print axioms XuGap.Sprint27.two_letter
#print axioms XuGap.Sprint27.single_contact
#print axioms XuGap.Sprint27.double_contact
#print axioms XuGap.Sprint27.mixed_survives
#print axioms XuGap.Sprint27.measured_two
