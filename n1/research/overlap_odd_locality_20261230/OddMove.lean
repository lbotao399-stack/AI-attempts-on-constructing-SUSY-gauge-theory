import OddCancel

/-!
# Move one odd test past a field of arbitrary parity on a fixed vector
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory LocalStress
namespace OddLocal
variable {T : Theory}

open CurrentBalance Set GoT.Deriv

theorem commute_at (s : Seed T) (d : Data T) (v : T.U.smooth) (m : Small T v)
    (V W : T.L) (pV : T.par V = -V) (f g : Test)
    (cf : HasCompactSupport f) (cg : HasCompactSupport g)
    {u : E4} (du : Direction u) (h : Faces u f g) :
    T.field V f (T.field W g v) = T.field (T.par W) g (T.field V f v) := by
  have e := s.local_even (W + T.par W) V (by rw [map_add, parity_twice, add_comm])
    g f (faces_space (swap_faces h))
  have o := cancel s d v m V (W - T.par W) pV
    (by rw [map_sub, parity_twice, neg_sub]) f g cf cg du h
  have q := DFunLike.congr_fun e v
  simp only [pair, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
    Module.End.mul_apply] at q o
  rw [← sub_eq_zero]
  apply (smul_eq_zero.mp (show (2 : ℂ) • _ = (0 : T.U.smooth) from ?_)).resolve_left (by norm_num)
  rw [two_smul]
  linear_combination (norm := abel) o - q

theorem commute_avg (s : Seed T) (d : Data T) (v : T.U.smooth) (m : Small T v)
    (V W : T.L) (pV : T.par V = -V) (f g : Test)
    (cf : HasCompactSupport f) (cg : HasCompactSupport g)
    {u : E4} (du : Direction u) (A : Set E4) (h : ∀ z ∈ A, Faces u (tr z f) g) :
    ∀ a ∈ mix f A, T.field V a (T.field W g v) = T.field (T.par W) g (T.field V a v) := by
  refine mix_ind (fun a => T.field V a (T.field W g v) =
    T.field (T.par W) g (T.field V a v))
    (fun z hz => commute_at s d v m V W pV _ _ (compact_tr f cf z) cg du (h z hz)) ?_
  intro j l hj hl a b _ _ _
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hj,hl]

#print axioms OddLocal.commute_at
#print axioms OddLocal.commute_avg
end OddLocal
