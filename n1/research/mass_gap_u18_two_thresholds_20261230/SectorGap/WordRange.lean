import SectorGap.Uniform
import CoreDense
import WardLib.ModelCharges

/-!
# A scalar moment criterion on ordinary vacuum words

All arguments belong to the Hilbert space of a single GoT theory.
In particular, the range test below has no graph projection, closed
field, net, or chosen realization of the current multiplet in it.
-/

noncomputable section
open GoT GoT.Ward MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap

namespace SectorGap.WordRange

variable {T : Theory} {X Y : Module.End ℂ T.U.smooth}

/-- Continuity for the energy seminorms with the test functions fixed. -/
def Controlled (T : Theory) (X : Module.End ℂ T.U.smooth) : Prop :=
  ∀ k, ∃ (n : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ v : T.U.smooth,
    ‖(T.U.energy k (X v) : T.H)‖ ≤ C * ‖(T.U.energy n v : T.H)‖

theorem unit (T : Theory) : Controlled T 1 :=
  fun k => ⟨k,1,zero_le_one,fun v => by simp⟩

theorem controlled_field (h : SYM T) (V : T.L) (f : Test) :
    Controlled T (T.field V f) := by
  obtain ⟨N,b⟩ := h.field_bound V
  intro k
  obtain ⟨C,s,c⟩ := b k
  let a := C * s.sup (schwartzSeminormFamily ℂ E4 ℂ) f
  exact ⟨k + N,|a|,abs_nonneg _,fun v => (c f v).trans
    (mul_le_mul_of_nonneg_right (le_abs_self a) (norm_nonneg _))⟩

theorem Controlled.add (h : SYM T) (hx : Controlled T X) (hy : Controlled T Y) :
    Controlled T (X + Y) := by
  intro k
  obtain ⟨a,C,c,u⟩ := hx k
  obtain ⟨b,D,d,v⟩ := hy k
  refine ⟨max a b,C+D,add_nonneg c d,fun w => ?_⟩
  rw [LinearMap.add_apply,map_add,Submodule.coe_add,add_mul]
  exact (norm_add_le _ _).trans (add_le_add
    ((u w).trans (mul_le_mul_of_nonneg_left (energy_mono h.spectrum w (le_max_left a b)) c))
    ((v w).trans (mul_le_mul_of_nonneg_left (energy_mono h.spectrum w (le_max_right a b)) d)))

theorem Controlled.smul (hx : Controlled T X) (z : ℂ) : Controlled T (z • X) := by
  intro k
  obtain ⟨n,C,c,u⟩ := hx k
  refine ⟨n,‖z‖*C,mul_nonneg (norm_nonneg _) c,fun w => ?_⟩
  rw [LinearMap.smul_apply,map_smul,Submodule.coe_smul,norm_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (u w) (norm_nonneg _)

theorem Controlled.mul (hx : Controlled T X) (hy : Controlled T Y) :
    Controlled T (X * Y) := by
  intro k
  obtain ⟨a,C,c,u⟩ := hx k
  obtain ⟨b,D,d,v⟩ := hy a
  refine ⟨b,C*D,mul_nonneg c d,fun w => ?_⟩
  rw [Module.End.mul_apply,mul_assoc]
  exact (u (Y w)).trans (mul_le_mul_of_nonneg_left (v w) c)

/-- The scalar slot of an odd name is discarded by the parity projection. -/
def act (T : Theory) (p : Bool) (V : T.L) (z : ℂ) (f : Test) : Module.End ℂ T.U.smooth :=
  T.field (part T p V) f + ((if p then 0 else z) * ∫ x, f x) • 1

def back (T : Theory) (p : Bool) (V : T.L) (z : ℂ) (f : Test) : Module.End ℂ T.U.smooth :=
  T.field (T.star (part T p V)) (GoT.cj f) + conj ((if p then 0 else z) * ∫ x, f x) • 1

def positive (T : Theory) (p : Bool) (V : T.L) (z : ℂ) (f : Test) :
    Module.End ℂ T.U.smooth :=
  1 + back T p V z f * act T p V z f

theorem controlled_positive (h : SYM T) (p : Bool) (V : T.L) (z : ℂ) (f : Test) :
    Controlled T (positive T p V z f) :=
  (unit T).add h (((controlled_field h _ _).add h ((unit T).smul _)).mul
    ((controlled_field h _ _).add h ((unit T).smul _)))

theorem formal (h : SYM T) (p : Bool) (V : T.L) (z : ℂ) (f : Test) (x y : T.U.smooth) :
    ⟪(y : T.H),(act T p V z f x : T.H)⟫_ℂ =
      ⟪(back T p V z f y : T.H),(x : T.H)⟫_ℂ := by
  simp only [act,back,LinearMap.add_apply,LinearMap.smul_apply,Module.End.one_apply,
    Submodule.coe_add,Submodule.coe_smul,inner_add_left,inner_add_right,inner_smul_left,
    inner_smul_right,starRingEnd_self_apply,h.field_star _ f (GoT.cj f) (fun _ => rfl)]

/-- The trial vectors and targets are finite linear combinations of
compact words applied to Ω. Only three scalar readings occur. -/
def TestRange (T : Theory) (X : Module.End ℂ T.U.smooth) : Prop :=
  ∀ x ∈ T.localVectors, ∀ ε : ℝ, 0 < ε → ∃ y ∈ T.localVectors,
    (⟪(x : T.H),(x : T.H)⟫_ℂ).re + (⟪(X y : T.H),(X y : T.H)⟫_ℂ).re <
    2 * (⟪(x : T.H),(X y : T.H)⟫_ℂ).re + ε

theorem test_iff (T : Theory) (X : Module.End ℂ T.U.smooth) :
    TestRange T X ↔ ∀ x ∈ T.localVectors, ∀ ε : ℝ, 0 < ε → ∃ y ∈ T.localVectors,
    dist (x : T.H) (X y : T.H) < ε := by
  have e (x y : T.U.smooth) : dist (x : T.H) (X y : T.H) ^ 2 =
      (⟪(x : T.H),(x : T.H)⟫_ℂ).re - 2 * (⟪(x : T.H),(X y : T.H)⟫_ℂ).re +
      (⟪(X y : T.H),(X y : T.H)⟫_ℂ).re := by
    have self (v : T.H) : (⟪v,v⟫_ℂ).re = ‖v‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) v
    rw [self, self, dist_eq_norm]
    exact norm_sub_sq (𝕜 := ℂ) _ _
  constructor
  · intro h x hx ε hε
    obtain ⟨y,hy,b⟩ := h x hx (ε^2) (sq_pos_of_pos hε)
    refine ⟨y,hy,lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
    rw [e]
    linarith
  intro h x hx ε hε
  obtain ⟨y,hy,b⟩ := h x hx (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
  have d := pow_lt_pow_left₀ b dist_nonneg (show (2:ℕ) ≠ 0 by decide)
  rw [e,Real.sq_sqrt hε.le] at d
  exact ⟨y,hy,by linarith⟩

theorem TestRange.dense (h : SYM T) (t : TestRange T X) :
    DenseRange fun v : T.U.smooth => (X v : T.H) := by
  intro v
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨_,⟨x,hx,rfl⟩,a⟩ := Metric.mem_closure_iff.mp
    (LocalCore.total_of_sym h v) _ (half_pos hε)
  obtain ⟨y,_,b⟩ := (test_iff T X).mp t x hx _ (half_pos hε)
  refine ⟨_,⟨y,rfl⟩,?_⟩
  exact (dist_triangle v (x : T.H) (X y : T.H)).trans_lt
    ((add_lt_add a b).trans_eq (add_halves ε))

theorem Controlled.test (h : SYM T) (c : Controlled T X)
    (d : DenseRange fun v : T.U.smooth => (X v : T.H)) : TestRange T X := by
  apply (test_iff T X).mpr
  intro x _ ε hε
  obtain ⟨_,⟨v,rfl⟩,a⟩ := Metric.mem_closure_iff.mp (d (x : T.H)) _ (half_pos hε)
  obtain ⟨n,C,hC,u⟩ := c 0
  have pc : 0 < C + 1 := by linarith
  obtain ⟨w,hw,b⟩ := h.cyclic v n (ε / 2 / (C + 1)) (div_pos (half_pos hε) pc)
  have e : dist (X v : T.H) (X w : T.H) < ε/2 := by
    rw [dist_eq_norm,← Submodule.coe_sub,← map_sub]
    have z := u (v-w)
    rw [PoincareRep.energy,pow_zero,Module.End.one_apply] at z
    refine z.trans_lt (lt_of_le_of_lt ?_ ((lt_div_iff₀ pc).mp b))
    rw [mul_add,mul_one,mul_comm _ C]
    exact le_add_of_nonneg_right (norm_nonneg _)
  exact ⟨w,hw,(dist_triangle (x : T.H) (X v : T.H) (X w : T.H)).trans_lt
    ((add_lt_add a e).trans_eq (add_halves ε))⟩

/-- This hypothesis mentions only GoT fields of the given theory.
The words can have arbitrary finite length. -/
def Moments (T : Theory) : Prop :=
  ∀ (p q : Bool) (V W : T.L) (z w : ℂ) (f g : Test),
    HasCompactSupport ⇑f → HasCompactSupport ⇑g → XuGap.apart (tsupport f) (tsupport g) →
      TestRange T (positive T p V z f * positive T q W w g)

end SectorGap.WordRange

#print axioms SectorGap.WordRange.controlled_positive
#print axioms SectorGap.WordRange.test_iff
#print axioms SectorGap.WordRange.TestRange.dense
#print axioms SectorGap.WordRange.Controlled.test
