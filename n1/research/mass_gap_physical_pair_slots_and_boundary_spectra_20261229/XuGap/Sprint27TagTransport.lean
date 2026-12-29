import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.Data.Complex.Basic

/-!
# Moving already born tags past the residual contact and a rectangular column

All source variables are odd. The first summand carries the measured tags,
the second carries the remaining microscopic slots. Left contractions read
the tag word in its given order. No commutativity of odd variables is used.
-/

noncomputable section
namespace XuGap.Sprint27
open ExteriorAlgebra

abbrev Grass (V : Type) [AddCommGroup V] [Module ℂ V] := ExteriorAlgebra ℂ V

variable {T V W X : Type} [AddCommGroup T] [Module ℂ T] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup X] [Module ℂ X]

abbrev cut (d : Module.Dual ℂ V) : Grass V →ₗ[ℂ] Grass V :=
  CliffordAlgebra.contractLeft (Q := 0) d

theorem cut_letter (d : Module.Dual ℂ V) (v : V) (p : Grass V) :
    cut d (ι ℂ v * p) = d v • p - ι ℂ v * cut d p :=
  CliffordAlgebra.contractLeft_ι_mul d v p

theorem cut_map (B : V →ₗ[ℂ] W) (d : Module.Dual ℂ W) (p : Grass V) :
    cut d (map B p) = map B (cut (d.comp B) p) := by
  induction p using CliffordAlgebra.left_induction with
  | algebraMap r => simp [cut]
  | add _ _ ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | ι_mul p v ih =>
    change cut d (map B (ι ℂ v * p)) = map B (cut (d.comp B) (ι ℂ v * p))
    rw [map_mul (map B), map_apply_ι, cut_letter, ih, cut_letter, map_sub, map_smul, map_mul (map B),
      map_apply_ι, LinearMap.comp_apply]

/-- Left differentiation in order, including the signs of crossings. -/
def cuts : List (Module.Dual ℂ V) → Grass V →ₗ[ℂ] Grass V
  | [] => LinearMap.id
  | d :: ds => (cuts ds).comp (cut d)

theorem cuts_map (B : V →ₗ[ℂ] W) (ds : List (Module.Dual ℂ W)) (p : Grass V) :
    cuts ds (map B p) = map B (cuts (ds.map fun d => d.comp B) p) := by
  induction ds generalizing p with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.map_cons, cuts, LinearMap.comp_apply, cut_map, ih]

def coeff (ds : List (Module.Dual ℂ V)) (p : Grass V) : ℂ :=
  algebraMapInv (cuts ds p)

theorem empty_map (B : V →ₗ[ℂ] W) (p : Grass V) :
    algebraMapInv (map B p) = algebraMapInv p := by
  induction p using ExteriorAlgebra.induction with
  | algebraMap => simp
  | ι v => simp [algebraMapInv]
  | mul _ _ ha hb => rw [map_mul, map_mul, ha, hb, map_mul]
  | add _ _ ha hb => rw [map_add, map_add, ha, hb, map_add]

theorem coeff_map (B : V →ₗ[ℂ] W) (ds : List (Module.Dual ℂ W)) (p : Grass V) :
    coeff ds (map B p) = coeff (ds.map fun d => d.comp B) p := by
  rw [coeff, cuts_map, empty_map, coeff]

theorem repeated_zero (d : Module.Dual ℂ V) (ds : List (Module.Dual ℂ V)) (p : Grass V) :
    coeff (d :: d :: ds) p = 0 := by
  change algebraMapInv (cuts ds (cut d (cut d p))) = 0
  rw [show cut d (cut d p) = 0 from CliffordAlgebra.contractLeft_contractLeft _ _,
    map_zero, map_zero]

abbrev PairData (V : Type) := ℂ × V × V

/-- One elementary exponential. Its nonconstant term squares to zero. -/
def factor (b : PairData V) : Grass V := 1 + b.1 • (ι ℂ b.2.1 * ι ℂ b.2.2)

def contact (L : List (PairData V)) : Grass V := (L.map factor).prod

def inverseList (L : List (PairData V)) : List (PairData V) :=
  L.reverse.map fun b => (-b.1, b.2)

theorem factor_cancel (a : ℂ) (u v : V) :
    factor (-a, u, v) * factor (a, u, v) = 1 := by
  have h : ι ℂ v * ι ℂ u = -(ι ℂ u * ι ℂ v) :=
    eq_neg_of_add_eq_zero_left (ι_add_mul_swap _ _)
  have z : (ι ℂ u * ι ℂ v) * (ι ℂ u * ι ℂ v) = 0 := by
    rw [← mul_assoc, mul_assoc (ι ℂ u), h, mul_neg, ← mul_assoc, ι_sq_zero, zero_mul,
      neg_zero, zero_mul]
  simp only [factor, neg_smul, add_mul, one_mul, neg_mul, mul_add, mul_one,
    smul_mul_assoc, mul_smul_comm, z, smul_zero, neg_zero, add_zero, add_assoc, neg_add_cancel]

theorem contact_cancel (L : List (PairData V)) :
    contact (inverseList L) * contact L = 1 := by
  induction L with
  | nil => simp [contact, inverseList]
  | cons b L ih =>
    have e : contact (inverseList (b :: L)) =
        contact (inverseList L) * factor (-b.1,b.2) := by
      simp [contact, inverseList]
    have g : contact (b :: L) = factor b * contact L := by simp [contact]
    rw [e, g, mul_assoc, ← mul_assoc (factor _), factor_cancel, one_mul, ih]

abbrev fstTag (T V : Type) [AddCommGroup T] [Module ℂ T] [AddCommGroup V] [Module ℂ V] :=
  LinearMap.fst ℂ T V

def tagCuts (J : List (Module.Dual ℂ T)) (p : Grass (T × V)) : Grass (T × V) :=
  cuts (J.map fun d => d.comp (fstTag T V)) p

def extract (J : List (Module.Dual ℂ T)) (p : Grass (T × V)) : Grass V :=
  map (LinearMap.snd ℂ T V) (tagCuts J p)

abbrev carry (B : V →ₗ[ℂ] W) : (T × V) →ₗ[ℂ] (T × W) :=
  LinearMap.prodMap LinearMap.id B

theorem extract_map (J : List (Module.Dual ℂ T)) (B : V →ₗ[ℂ] W) (p : Grass (T × V)) :
    extract J (map (carry B) p) = map B (extract J p) := by
  simp only [extract, tagCuts, cuts_map, List.map_map]
  rw [← AlgHom.comp_apply, map_comp_map, ← AlgHom.comp_apply (map B), map_comp_map]
  rfl

/-- The two minus signs arise from passing both odd letters. -/
theorem cut_pair (d : Module.Dual ℂ T) (b : PairData V) (p : Grass (T × V)) :
    cut (d.comp (fstTag T V)) (map (LinearMap.inr ℂ T V) (factor b) * p) =
      map (LinearMap.inr ℂ T V) (factor b) * cut (d.comp (fstTag T V)) p := by
  simp only [factor, map_add, map_one, map_smul, map_mul, map_apply_ι, add_mul, one_mul,
    smul_mul_assoc, mul_assoc, cut_letter, LinearMap.comp_apply, fstTag, LinearMap.fst_apply,
    LinearMap.inr_apply, map_zero, zero_smul, zero_sub, mul_neg, neg_neg]

theorem cut_contact (d : Module.Dual ℂ T) (L : List (PairData V)) (p : Grass (T × V)) :
    cut (d.comp (fstTag T V)) (map (LinearMap.inr ℂ T V) (contact L) * p) =
      map (LinearMap.inr ℂ T V) (contact L) * cut (d.comp (fstTag T V)) p := by
  induction L with
  | nil => simp [contact]
  | cons b L ih =>
    rw [show contact (b :: L) = factor b * contact L by simp [contact],
      map_mul (map (LinearMap.inr ℂ T V)), mul_assoc, cut_pair, ih, mul_assoc]

theorem extract_contact (J : List (Module.Dual ℂ T)) (L : List (PairData V))
    (p : Grass (T × V)) :
    extract J (map (LinearMap.inr ℂ T V) (contact L) * p) = contact L * extract J p := by
  have h : tagCuts J (map (LinearMap.inr ℂ T V) (contact L) * p) =
      map (LinearMap.inr ℂ T V) (contact L) * tagCuts J p := by
    induction J generalizing p with
    | nil => rfl
    | cons d J ih =>
      change tagCuts J (cut (d.comp (fstTag T V)) _) = _ * tagCuts J (cut _ p)
      rw [cut_contact, ih]
  have e : (LinearMap.snd ℂ T V).comp (LinearMap.inr ℂ T V) = LinearMap.id := rfl
  rw [extract, h, map_mul, ← AlgHom.comp_apply, map_comp_map, e, map_id, AlgHom.id_apply]
  rfl

/-- Strip only the residual contact, before the auxiliary substitution. -/
def reset (L : List (PairData V)) (B : V →ₗ[ℂ] W) (p : Grass (T × V)) : Grass (T × W) :=
  map (carry B) (map (LinearMap.inr ℂ T V) (contact (inverseList L)) * p)

theorem move_tags (J : List (Module.Dual ℂ T)) (L : List (PairData V))
    (B : V →ₗ[ℂ] W) (p : Grass (T × V)) :
    extract J (reset L B p) = map B (contact (inverseList L) * extract J p) := by
  rw [reset, extract_map, extract_contact]

theorem reset_once (J : List (Module.Dual ℂ T)) (L : List (PairData V))
    (B : V →ₗ[ℂ] W) (p : Grass (T × V)) :
    extract J (reset L B (map (LinearMap.inr ℂ T V) (contact L) * p)) =
      map B (extract J p) := by
  rw [move_tags, extract_contact, ← mul_assoc, contact_cancel, one_mul]

theorem empty_contact (L : List (PairData V)) : algebraMapInv (contact L) = 1 := by
  induction L with
  | nil => simp [contact]
  | cons b L ih =>
    rw [show contact (b :: L) = factor b * contact L by simp [contact], map_mul, ih]
    simp [factor, algebraMapInv]

theorem empty_return (J : List (Module.Dual ℂ T)) (L : List (PairData V))
    (B : V →ₗ[ℂ] W) (p : Grass (T × V)) :
    coeff [] (extract J (reset L B p)) = coeff J (map (fstTag T V) p) := by
  rw [move_tags]
  change algebraMapInv (map B _) = _
  rw [empty_map, map_mul, empty_contact, one_mul, extract, empty_map, coeff_map]
  rfl

end XuGap.Sprint27
end

#print axioms XuGap.Sprint27.cut_letter
#print axioms XuGap.Sprint27.cut_map
#print axioms XuGap.Sprint27.cuts_map
#print axioms XuGap.Sprint27.empty_map
#print axioms XuGap.Sprint27.coeff_map
#print axioms XuGap.Sprint27.repeated_zero
#print axioms XuGap.Sprint27.factor_cancel
#print axioms XuGap.Sprint27.contact_cancel
#print axioms XuGap.Sprint27.extract_map
#print axioms XuGap.Sprint27.cut_pair
#print axioms XuGap.Sprint27.cut_contact
#print axioms XuGap.Sprint27.extract_contact
#print axioms XuGap.Sprint27.move_tags
#print axioms XuGap.Sprint27.reset_once
#print axioms XuGap.Sprint27.empty_contact
#print axioms XuGap.Sprint27.empty_return
