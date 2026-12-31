import ChargeLimit.WardPass

/-! Insert a slot at any position, preserving the order of all
external labels. The sign depends only on the spectators to
its right and the parity of the inserted label. -/
noncomputable section
open Paper Matrix MeasureTheory
namespace ChargeLimit.LatticeWard
open ChargeLimit.Finite Contact
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ} {Z : MatrixZ} {k : ℕ}
variable {O A B : Observable N} {x : Fin k → Lattice N} {l : Fin k → Paper.Field}
variable {J : Current N}
open Ordered Filter
open scoped SchwartzMap Topology
variable {a : ℝ} {g : 𝓢(Points (k+1),ℂ)} {L : Regulators}
open Physical (sign parity sign_sq)
variable {j : Fin (k+1)} {b : Paper.Field} {p : Lattice N}

def place {E : Type} (j : Fin (k+1)) (x : E) (f : Fin k → E) : Fin (k+1) → E :=
  Fin.insertNth j x f

@[simp] lemma place_self {E : Type} (j : Fin (k+1)) (x : E) (f : Fin k → E) :
    place j x f j = x := Fin.insertNth_apply_same _ _ _

@[simp] lemma place_skip {E : Type} (j : Fin (k+1)) (x : E) (f : Fin k → E)
    (i : Fin k) : place j x f (j.succAbove i) = f i := Fin.insertNth_apply_succAbove _ _ _ _

lemma sum_place {E : Type} [Fintype E] (j : Fin (k+1)) (F : (Fin (k+1) → E) → ℂ) :
    (∑ y, F y) = ∑ f : Fin k → E, ∑ x : E, F (place j x f) := by
  rw [← (Fin.insertNthEquiv (fun _ : Fin (k+1) => E) j).sum_comp,
    Fintype.sum_prod_type,Finset.sum_comm]
  rfl

lemma place_zero {E : Type} (x : E) (f : Fin k → E) : place 0 x f = Fin.cons x f :=
  Fin.insertNth_zero' x f

lemma place_succ {E : Type} (i : Fin (k+1)) (x : E) (f : Fin (k+1) → E) :
    place i.succ x f = Fin.cons (f 0) (place i x (fun r => f r.succ)) := by
  have he : Fin.cons (f 0) (fun r : Fin k => f r.succ) = f := by
    funext r
    cases r using Fin.cases <;> simp
  exact (congrArg (place i.succ x) he).symm.trans
    (Fin.insertNth_succ_cons i x (f 0) (fun r => f r.succ))

def trail (j : Fin (k+1)) (l : Fin k → Paper.Field) : ℂ :=
  suffix (place j (.bilinear true) l) j

lemma trail_zero (l : Fin k → Paper.Field) : trail 0 l = wordSign l := by
  simp [trail,place_zero,suffix_zero]

lemma trail_succ (i : Fin (k+1)) (l : Fin (k+1) → Paper.Field) :
    trail i.succ l = trail i (fun r => l r.succ) := by
  simp [trail,place_succ,suffix_succ]

lemma pass_zero (hz : Graded Z) (l : Fin k → Paper.Field) (x : Fin k → Lattice N)
    (U : GaugeField (N*2)) (p : Lattice N) (b : Paper.Field) :
    letters Z l x U * Finite.mixed Z p U b =
      cross (trail 0 l) b • letters Z (place 0 b l) (place 0 p x) U := by
  rw [cross_mixed hz,trail_zero,place_zero,place_zero,letters_cons]
  simp

theorem pass (hz : Graded Z) (l : Fin k → Paper.Field) (x : Fin k → Lattice N)
    (U : GaugeField (N*2)) (j : Fin (k+1)) (p : Lattice N) (b : Paper.Field) :
    letters Z l x U * Finite.mixed Z p U b =
      cross (trail j l) b • letters Z (place j b l) (place j p x) U := by
  induction k with
  | zero => rw [show j = 0 from Fin.ext (by omega)]; exact pass_zero hz l x U p b
  | succ k ih =>
    cases j using Fin.cases with
    | zero => exact pass_zero hz l x U p b
    | succ i =>
      rw [trail_succ,place_succ,place_succ,letters_cons,letters_cons,mul_assoc,ih _ _ i,
        mul_smul_comm]
      simp

lemma place_last {E : Type} (x : E) (f : Fin k → E) :
    place (Fin.last k) x f = append f x := Fin.insertNth_last' x f

lemma trail_last (l : Fin k → Paper.Field) : trail (Fin.last k) l = 1 := by
  unfold trail suffix
  refine Finset.prod_eq_one fun i _ => ?_
  rw [if_neg (not_lt.mpr (Fin.le_last i))]

lemma trail_square (j : Fin (k+1)) (l : Fin k → Paper.Field) :
    trail j l * trail j l = 1 := by
  unfold trail suffix
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => ?_
  split
  · exact sign_sq _
  exact one_mul _

lemma place_change {E : Type} (j : Fin (k+1)) (x y : E) (f : Fin k → E) :
    Function.update (place j x f) j y = place j y f := Fin.update_insertNth _ _ _ _

def probe (a : ℝ) (g : Points (k+1) → ℂ) (j : Fin (k+1)) (x : Fin k → Lattice N)
    (p : Lattice N) := g (sample a (place j p x))

theorem probe_zero (hg : TimeOrdered g) (a : ℝ) (j : Fin (k+1)) (x : Fin k → Lattice N)
    (i : Fin k) : probe a g j x (x i) = 0 := by
  by_contra he
  have hi := ordered_injective (x:=place j (x i) x) (a:=a) hg he
  exact (Fin.succAbove_ne j i) (hi (by rw [place_skip,place_self]))

end ChargeLimit.LatticeWard
