import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel

/-!
A uniform first mark on the lifted four-lattice. A letter is identified by its
occurrence, even if several letters occupy the same site. All coefficients are
in the common signed frame, before applying any external spin test.
-/

noncomputable section
namespace XuGap.Sprint02

abbrev Site := Fin 4 → ℤ
abbrev Digit (L : ℕ) := Fin 4 → ZMod L

variable {L : ℕ} [NeZero L]

def residue (L : ℕ) (r : Site) : Digit L := fun k => r k
def liftDigit (u : Digit L) : Site := fun k => (u k).val

/-- The choice of section can be the centered box of the physical block. -/
structure Section4 (L : ℕ) where
  rep : Digit L → Site
  reduces : ∀ a, residue L (rep a) = a

def box (L : ℕ) [NeZero L] (origin : Site) : Section4 L where
  rep u := origin + liftDigit (u - residue L origin)
  reduces u := by
    funext k
    simp [liftDigit, residue]

def carry (s : Section4 L) (u : Digit L) (r : Site) : Site :=
  fun k => (s.rep u k + r k - s.rep (u + residue L r) k) / (L : ℤ)

omit [NeZero L] in
theorem regroup_site (s : Section4 L) (u : Digit L) (r : Site) (k : Fin 4) :
    s.rep u k + r k =
      s.rep (u + residue L r) k + carry s u r k * (L : ℤ) := by
  have h : ∀ a, (s.rep a k : ZMod L) = a k := fun a => congrFun (s.reduces a) k
  have hd : (L : ℤ) ∣ s.rep u k + r k - s.rep (u + residue L r) k := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [Int.cast_sub, Int.cast_add, h, Pi.add_apply, residue, sub_self]
  unfold carry
  rw [Int.ediv_mul_cancel hd]
  abel

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The same displacement may carry many spin, path or contact labels. -/
structure Row (E : Type) [NormedAddCommGroup E] where
  I : Type
  pos : I → Site
  d : I → E
  absSum : Summable (fun i => ‖d i‖)

def Row.total (x : Row E) : E := ∑' i, x.d i

/-- A free end or a signed join after fixing the *whole* even mass row.
The send, relative mass anchor, both ordered legs and open end may be part
of V. There is no constraint relating different landing residues. -/
structure Kernel (L : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  V : Type
  off : Digit L × V → Site
  op : Digit L × V → E →L[ℝ] E
  absSum : Summable (fun p => ‖op p‖)

omit [NeZero L] in
def landing (x : Row E) (K : Kernel L E) :
    Equiv.Perm ((Digit L × K.V) × x.I) where
  toFun p := ((p.1.1 + residue L (x.pos p.2), p.1.2), p.2)
  invFun p := ((p.1.1 - residue L (x.pos p.2), p.1.2), p.2)
  left_inv p := by simp
  right_inv p := by simp

omit [NeZero L] in
theorem landing_abs (x : Row E) (K : Kernel L E) :
    Summable (fun p : (Digit L × K.V) × x.I => ‖K.op p.1 (x.d p.2)‖) := by
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun p => (K.op p.1).le_opNorm (x.d p.2))
    (K.absSum.mul_of_nonneg x.absSum (fun _ => norm_nonneg _) (fun _ => norm_nonneg _))

/-- Enumerate the *source* child u, not the landing residue. Keep the
coarse carry in the next position, even when the present read is zero. -/
def push (s : Section4 L) (x : Row E) (K : Kernel L E) : Row E where
  I := (Digit L × K.V) × x.I
  pos p := carry s p.1.1 (x.pos p.2) + K.off (landing x K p).1
  d p := K.op (landing x K p).1 (x.d p.2)
  absSum := (landing x K).summable_iff.mpr (landing_abs x K)

variable [CompleteSpace E]

omit [NeZero L] in
theorem fullchild (s : Section4 L) (x : Row E) (K : Kernel L E) :
    (push s x K).total = ∑' p, K.op p x.total := by
  let f : (Digit L × K.V) × x.I → E := fun p => K.op p.1 (x.d p.2)
  have hf : Summable f := (landing_abs x K).of_norm
  calc
    (push s x K).total = ∑' p, f (landing x K p) := rfl
    _ = ∑' p, f p := (landing x K).tsum_eq f
    _ = ∑' p, ∑' i, K.op p (x.d i) := hf.tsum_prod
    _ = _ := tsum_congr fun p => ((K.op p).hasSum x.absSum.of_norm.hasSum).tsum_eq

omit [NeZero L] in
theorem push_zero (s : Section4 L) (x : Row E) (K : Kernel L E) (hx : x.total = 0) :
    (push s x K).total = 0 := by
  simp [fullchild, hx]

def merge (x y : Row E) : Row E where
  I := x.I ⊕ y.I
  pos := Sum.elim x.pos y.pos
  d := Sum.elim x.d y.d
  absSum := Summable.sum _ x.absSum y.absSum

omit [NormedSpace ℝ E] in
theorem merge_total (x y : Row E) : (merge x y).total = x.total + y.total :=
  Summable.tsum_sum (f := Sum.elim x.d y.d) x.absSum.of_norm y.absSum.of_norm

def Row.size (x : Row E) : ℝ := ∑' i, ‖x.d i‖
def Kernel.size (K : Kernel L E) : ℝ := ∑' p, ‖K.op p‖

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem merge_size (x y : Row E) : (merge x y).size = x.size + y.size :=
  Summable.tsum_sum (f := fun i => ‖Sum.elim x.d y.d i‖) x.absSum y.absSum

omit [NeZero L] [CompleteSpace E] in
theorem push_size (s : Section4 L) (x : Row E) (K : Kernel L E) :
    (push s x K).size ≤ K.size * x.size := by
  have h := K.absSum.mul_of_nonneg x.absSum (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  calc
    _ = ∑' p : (Digit L × K.V) × x.I, ‖K.op p.1 (x.d p.2)‖ :=
      (landing x K).tsum_eq (fun p => ‖K.op p.1 (x.d p.2)‖)
    _ ≤ ∑' p : (Digit L × K.V) × x.I, ‖K.op p.1‖ * ‖x.d p.2‖ :=
      (landing_abs x K).tsum_le_tsum (fun p => (K.op p.1).le_opNorm _) h
    _ = _ := (K.absSum.tsum_mul_tsum x.absSum h).symm

def emptyRow (E : Type) [NormedAddCommGroup E] : Row E where
  I := Empty
  pos := Empty.elim
  d := Empty.elim
  absSum := (hasSum_fintype _).summable

/-- Singleton G and the complete mixed row K. Each step can use a different
nonlocal mass shape, hence a different join kernel. -/
structure Layer (L : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  cell : Section4 L
  single : Kernel L E
  mixed : Kernel L E
  join : Kernel L E

def evolve (A : ℕ → Layer L E) (g : Row E) : ℕ → Row E × Row E
  | 0 => (g, emptyRow E)
  | n + 1 =>
    let p := evolve A g n
    let a := A n
    (push a.cell p.1 a.single,
      merge (push a.cell p.2 a.mixed) (push a.cell p.1 a.join))

omit [NeZero L] in
theorem all_reference_ages (A : ℕ → Layer L E) (g : Row E) (hg : g.total = 0) (n : ℕ) :
    (evolve A g n).1.total = 0 ∧ (evolve A g n).2.total = 0 := by
  induction n with
  | zero => exact ⟨hg, by simp [evolve, Row.total, emptyRow]⟩
  | succ n ih =>
    simp only [evolve, merge_total, push_zero _ _ _ ih.1, push_zero _ _ _ ih.2, add_zero,
      and_self]

end XuGap.Sprint02

#print axioms XuGap.Sprint02.regroup_site
#print axioms XuGap.Sprint02.landing_abs
#print axioms XuGap.Sprint02.fullchild
#print axioms XuGap.Sprint02.push_zero
#print axioms XuGap.Sprint02.merge_total
#print axioms XuGap.Sprint02.all_reference_ages
#print axioms XuGap.Sprint02.merge_size
#print axioms XuGap.Sprint02.push_size
