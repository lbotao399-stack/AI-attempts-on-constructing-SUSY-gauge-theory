import MassLift.Ordered
import LatticeDag.Scalar

/-! Apply the ordered translation to the finite Berezin integral on A. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag
open LatticeDag.BoundsSplit LatticeDag.Compact
open XuGap.ActualFiniteSU2OverlapU01
variable {tr : Trajectory}
/-- Scalar prescriptions, with no size restriction. -/
abbrev Scalar := ℕ → ℕ → Label → Test → ℂ

def raw (R : Renormalization tr) (z : Scalar) (i N : ℕ) (p : Mark) :
    Config (tr.size i N) → Obs (tr.size i N) :=
  R.smear i N p.1 p.2 - z i N p.1 p.2 • 1

theorem raw_good (R : Renormalization tr) (z : Scalar) (i N : ℕ) (p : Mark) :
    raw R z i N p ∈ Compact.Good (tr.size i N) :=
  (Compact.Good _).sub_mem (good_smear R i N _ _)
    ((Compact.Good _).smul_mem _ (good_const 1))

def mixed (R : Renormalization tr) (z : Scalar) (i N : ℕ) (e : Mark → ℂ) (u t : Word) : ℂ :=
  expect (tr.β i N) (tr.m i N)
    ((u.map (raw R z i N)).prod * (t.map fun p => raw R z i N p - e p • 1).prod)

theorem whole (R : Renormalization tr) (z : Scalar) (i N : ℕ) (w : Word) :
    wordVal R z i N w =
      expect (tr.β i N) (tr.m i N) (w.map (raw R z i N)).prod := by
  unfold wordVal
  congr 1
  funext U
  rw [list_eval]
  simp only [wordObs, raw, Pi.sub_apply, Pi.smul_apply, Pi.one_apply,
    Algebra.algebraMap_eq_smul_one]

theorem start (R : Renormalization tr) (z : Scalar) (i N : ℕ) (e : Mark → ℂ) (w : Word) :
    mixed R z i N e w [] = wordVal R z i N w := by
  rw [whole, mixed, List.map_nil, List.prod_nil, mul_one]

/-- No positive-denominator premise. In the zero-denominator case both
sides use exactly the totalized division of the draft. -/
theorem finish (R : Renormalization tr) (z z' : Scalar) (i N : ℕ) (e : Mark → ℂ) (w : Word)
    (he : vac tr i N ≠ 0 → ∀ p : Mark, z' i N p.1 p.2 = z i N p.1 p.2 + e p) :
    mixed R z i N e [] w = wordVal R z' i N w := by
  rw [whole, mixed, List.map_nil, List.prod_nil, one_mul]
  by_cases h : vac tr i N = 0
  · unfold vac at h
    simp only [expect, h, div_zero]
  have eq : (fun p => raw R z i N p - e p • 1) = raw R z' i N := by
    funext p
    simp only [raw, he h p, add_smul, sub_sub]
  rw [eq]

theorem translate (R : Renormalization tr) (z : Scalar) (i N : ℕ) (e : Mark → ℂ) :
    Translation (mixed R z i N e) e := by
  intro u p t
  let A := raw R z i N
  let B (q : Mark) := A q - e q • 1
  have ga : ∀ v : Word, (v.map A).prod ∈ Compact.Good _ :=
    fun v => good_list _ fun x hx => by
      obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
      exact raw_good R z i N q
  have gb : (t.map B).prod ∈ Compact.Good _ := good_list _ fun x hx => by
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
    exact (Compact.Good _).sub_mem (raw_good R z i N q)
      ((Compact.Good _).smul_mem _ (good_const 1))
  have split : (u.map A).prod * ((p :: t).map B).prod =
      ((u ++ [p]).map A).prod * (t.map B).prod - e p • ((u.map A).prod * (t.map B).prod) := by
    rw [List.map_cons, List.prod_cons, show B p = A p - e p • 1 from rfl,
      List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
      sub_mul, mul_sub, smul_mul_assoc, one_mul, mul_smul_comm, mul_assoc]
  change expect _ _ ((u.map A).prod * ((p :: t).map B).prod) = _
  rw [split, expect_sub _ _ (good_mul (ga _) gb) (good_mul (ga _) gb)]
  rfl

#print axioms MassLift.Scalar
#print axioms MassLift.raw
#print axioms MassLift.raw_good
#print axioms MassLift.mixed
#print axioms MassLift.whole
#print axioms MassLift.start
#print axioms MassLift.finish
#print axioms MassLift.translate

end MassLift
end
