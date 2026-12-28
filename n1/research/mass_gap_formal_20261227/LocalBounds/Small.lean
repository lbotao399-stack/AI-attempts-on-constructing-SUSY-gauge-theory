import XuGap.ChargeBounds
import XuGap.SchwartzBlock
import XuGap.TensorGap
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Analysis.NormedSpace.OperatorNorm.Completeness
import Mathlib.Tactic.Module
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# Uniform small-region measurements

Kai Xu, arXiv:2612.20720v2, Appendix D.2. The main result is
`XuGap.D3.small_region`. Its continuum inputs are `Vacuum`, `Units`,
`EnergyDomain` and `PhysicalNet`, with the original `Superalgebra` and
`EnergyCut`. The equivalent version using the closed graph alone is
`small_region_from_graph`. See `lift_measurement`, `short_radius` and
`PhysicalNet.affiliated_probe` for the application to D.3.

We give a resolvent proof of the domain step and a real-space proof of
the estimate. All powers and graded products act on a common smooth
submodule. The spatial argument bounds the first variation in the
**full** Hilbert space.
-/
noncomputable section

open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate Uniformity

namespace XuGap
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Submodule ℂ H}

/-- The elementary scale properties of N = 1 + H on the smooth vectors. -/
structure D3.Scale (N : Module.End ℂ D) : Prop where
  dense : Dense (D : Set H)
  total : ∀ j : ℕ, DenseRange fun x : D => ((N ^ j) x : H)
  expand : ∀ x, ‖x‖ ≤ ‖N x‖
  symm : ∀ x y, ⟪N x, y⟫_ℂ = ⟪x, N y⟫_ℂ

variable {N T : Module.End ℂ D}

open D3

theorem D3.Scale.powers (s : Scale N) (m : ℕ) :
    ∀ x : D, ‖x‖ ≤ ‖(N ^ m) x‖ := by
  induction m with
  | zero => exact fun _ => le_rfl
  | succ m ih =>
    rw [pow_succ']
    exact fun x => (ih x).trans (s.expand _)

def D3.bracket (X Y : Module.End ℂ D) : Module.End ℂ D := X * Y - Y * X

/-- Bounds for iterated time derivatives before moving powers of N. -/
def D3.Regular (N T : Module.End ℂ D) : Prop :=
  ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : D, ‖((bracket N)^[j] T) x‖ ≤ C * ‖N x‖

theorem D3.Regular.next (h : D3.Regular N T) : D3.Regular N (bracket N T) := by
  intro j
  simpa only [Function.iterate_succ_apply] using h (j + 1)

theorem D3.Regular.commutator (s : Scale N) (h : D3.Regular N T) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : D, ‖(N ^ m) (T x) - T ((N ^ m) x)‖ ≤ C * ‖(N ^ m) x‖ := by
  induction m generalizing T with
  | zero => exact ⟨0, le_rfl, by simp⟩
  | succ m ih =>
    obtain ⟨a,ha,ba⟩ := ih h
    obtain ⟨b,hb,bb⟩ := ih h.next
    obtain ⟨c,hc,bc⟩ := h.next 0
    change ∀ x, ‖(bracket N T) x‖ ≤ c * ‖N x‖ at bc
    refine ⟨a + b + c, by positivity, fun x => ?_⟩
    have he : (N ^ (m+1)) (T x) - T ((N ^ (m+1)) x) =
        ((N^m) (T (N x)) - T ((N^m) (N x))) +
        ((N^m) (bracket N T x) - bracket N T ((N^m) x)) +
        bracket N T ((N^m) x) := by
      rw [pow_succ]
      simp only [bracket, LinearMap.sub_apply, Module.End.mul_apply, map_sub]
      abel
    rw [he, add_mul, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ?_ ?_)) ?_)
    · simpa only [pow_succ, Module.End.mul_apply] using ba (N x)
    · rw [pow_succ', Module.End.mul_apply]
      exact (bb x).trans (mul_le_mul_of_nonneg_left (s.expand _) hb)
    · simpa only [pow_succ', Module.End.mul_apply] using bc ((N^m) x)

theorem D3.Regular.growth (s : Scale N) (h : D3.Regular N T) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : D, ‖(N ^ m) (T x)‖ ≤ C * ‖(N ^ (m+1)) x‖ := by
  obtain ⟨a,ha,ba⟩ := h.commutator s m
  obtain ⟨b,hb,bb⟩ := h 0
  change ∀ x, ‖T x‖ ≤ b * ‖N x‖ at bb
  refine ⟨a+b, by positivity, fun x => ?_⟩
  rw [pow_succ', Module.End.mul_apply, add_mul]
  exact (le_trans (le_of_eq (congrArg norm
    (sub_add_cancel ((N^m) (T x)) (T ((N^m) x))).symm)) (norm_add_le _ _)).trans (add_le_add
    ((ba x).trans (mul_le_mul_of_nonneg_left (s.expand _) ha)) (bb _))

/-- The generator in this proof is skew symmetric. -/
def D3.Skew (T : Module.End ℂ D) : Prop := ∀ x y, ⟪T x, y⟫_ℂ = -⟪x, T y⟫_ℂ

def D3.shift (a : ℝ) (T : Module.End ℂ D) : Module.End ℂ D := (a : ℂ) • 1 + T

theorem D3.shift_apply (a : ℝ) (T : Module.End ℂ D) (x : D) :
    shift a T x = (a : ℂ) • x + T x := rfl

theorem D3.Skew.real (h : Skew T) (x : D) : (⟪x, T x⟫_ℂ).re = 0 := by
  have hx := h x x
  rw [← inner_conj_symm] at hx
  have he := congrArg Complex.re hx
  simp only [Complex.conj_re, Complex.neg_re] at he
  linarith

private theorem self_re {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (x : V) : (⟪x,x⟫_ℂ).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x

theorem D3.Skew.lower (h : Skew T) (a : ℝ) (x : D) : a * ‖x‖ ≤ ‖shift a T x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hx)
  have he := (Complex.re_le_norm ⟪x, shift a T x⟫_ℂ).trans (norm_inner_le_norm _ _)
  rw [shift_apply, inner_add_right, inner_smul_right, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, h.real, add_zero,
    self_re] at he
  rw [shift_apply]
  rw [mul_left_comm _ a, ← sq]
  exact he

/-- A smooth energy norm controls the graph of any specified remote smear. -/
def D3.WeightedDense (N X : Module.End ℂ D) (m : ℕ) : Prop :=
  DenseRange fun x : D => ((N ^ m) (X x) : H)

/-- Work one power above the requested norm. Moving a single N between the
slots controls a putative vector orthogonal to the image, without ever
applying an unbounded operator to that vector. -/
theorem D3.dense_shift [CompleteSpace H] (s : Scale N) (r : D3.Regular N T)
    (k : Skew T) (m : ℕ) :
    ∃ b : ℝ, 0 < b ∧ ∀ a ≥ b, WeightedDense N (shift a T) m := by
  obtain ⟨c,hc,bc⟩ := r.commutator s (m+1)
  obtain ⟨d,hd,bd⟩ := r.growth s m
  refine ⟨c+1, by positivity, fun a ha => ?_⟩
  have ha' : 0 < a := by linarith
  let L : D →ₗ[ℂ] H := D.subtype.comp ((N ^ m) * shift a T)
  have ortho (y : H) (hy : ∀ x : D, ⟪y, L x⟫_ℂ = 0) : y = 0 := by
    have estimate (x : D) :
        ‖(N ^ (m+1)) x‖ ^ 2 ≤ ‖((N ^ (m+2)) x : H) - y‖ * ((a+d) * ‖(N ^ (m+2)) x‖) := by
      let z := (N ^ (m+1)) x
      have hcomm := (Complex.re_le_norm ⟪z, T z - (N ^ (m+1)) (T x)⟫_ℂ).trans
        (norm_inner_le_norm _ _)
      rw [inner_sub_right, Complex.sub_re, k.real, norm_sub_rev] at hcomm
      have hlow : ‖z‖ ^ 2 ≤ (⟪((N ^ (m+2)) x : H), L x⟫_ℂ).re := by
        change ‖z‖ ^ 2 ≤ (⟪(N ^ (m+2)) x, (N ^ m) (shift a T x)⟫_ℂ).re
        rw [pow_succ' N (m+1), Module.End.mul_apply, s.symm,
          ← Module.End.mul_apply, ← pow_succ', shift_apply, map_add, map_smul,
          inner_add_right, inner_smul_right, Complex.add_re, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, self_re]
        have hz := hcomm.trans (mul_le_mul_of_nonneg_left (bc x) (norm_nonneg _))
        change ‖z‖ ^ 2 ≤ a * ‖z‖ ^ 2 + (⟪z, (N ^ (m+1)) (T x)⟫_ℂ).re
        have hz' : 0 - (⟪z, (N ^ (m+1)) (T x)⟫_ℂ).re ≤ ‖z‖ * (c * ‖z‖) := hz
        linarith [mul_le_mul_of_nonneg_right ha (sq_nonneg ‖z‖)]
      have hupp : ‖L x‖ ≤ (a+d) * ‖(N ^ (m+2)) x‖ := by
        change ‖(N ^ m) (shift a T x)‖ ≤ _
        rw [shift_apply, map_add, map_smul, add_mul]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ha'.le,
            pow_succ' N (m+1), Module.End.mul_apply, pow_succ' N m, Module.End.mul_apply]
          exact mul_le_mul_of_nonneg_left ((s.expand _).trans (s.expand _)) ha'.le
        · rw [pow_succ' N (m+1), Module.End.mul_apply]
          exact (bd x).trans (mul_le_mul_of_nonneg_left (s.expand _) hd)
      refine hlow.trans ?_
      rw [← sub_zero ⟪((N ^ (m+2)) x : H), L x⟫_ℂ, ← hy x, ← inner_sub_left]
      exact (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left hupp (norm_nonneg _)))

    apply s.dense.eq_zero_of_inner_left
    intro v
    have bound (w : H) :
        ‖⟪w, (v : H)⟫_ℂ‖ ^ 2 ≤ ‖w - y‖ * ((a+d) * ‖w‖) * ‖N v‖ ^ 2 := by
      refine (s.total (m+2)).induction_on w (isClosed_le (by fun_prop) (by fun_prop)) ?_
      intro x
      change ‖⟪(N ^ (m+2)) x, v⟫_ℂ‖ ^ 2 ≤
        ‖((N ^ (m+2)) x : H) - y‖ * ((a+d) * ‖(N ^ (m+2)) x‖) * ‖N v‖ ^ 2
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (estimate x) (sq_nonneg _))
      rw [pow_succ' N (m+1), Module.End.mul_apply, s.symm, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) _
    have h0 := bound y
    rw [sub_self, norm_zero, zero_mul, zero_mul] at h0
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg ⟪y,(v : H)⟫_ℂ])
  change Dense (LinearMap.range L : Set H)
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff]
  exact eq_bot_iff.mpr fun y hy => (Submodule.mem_bot ℂ).mpr
    (ortho y fun x => (Submodule.mem_orthogonal' _ _).mp hy _ ⟨x,rfl⟩)

/-- R is the bounded inverse on a dense image. -/
structure D3.Inverse (T : Module.End ℂ D) (a : ℝ) (R : H →L[ℂ] H) : Prop where
  positive : 0 < a
  dense : DenseRange fun x : D => (shift a T x : H)
  undo : ∀ x : D, R (shift a T x) = (x : H)
  bound : ∀ v, a * ‖R v‖ ≤ ‖v‖

variable {a b : ℝ} {R U : H →L[ℂ] H}

theorem D3.inverse_exists [CompleteSpace H] (k : Skew T) (ha : 0 < a)
    (hd : WeightedDense N (shift a T) 0) : ∃ R, Inverse T a R := by
  let L : D →ₗ[ℂ] H := D.subtype.comp (shift a T)
  have dense : DenseRange L := by
    simpa only [WeightedDense, pow_zero, Module.End.one_apply] using hd
  have inj : Function.Injective L := by
    intro x y h
    have hz : L (x - y) = 0 := by rw [map_sub, h, sub_self]
    have hl : a * ‖x-y‖ ≤ ‖L (x-y)‖ := k.lower a (x-y)
    rw [hz, norm_zero] at hl
    exact sub_eq_zero.mp (norm_le_zero_iff.mp
      (le_of_mul_le_mul_left (by simpa only [mul_zero] using hl) ha))
  let E := LinearEquiv.ofInjective L inj
  let f : LinearMap.range L →L[ℂ] H :=
    (D.subtype.comp E.symm.toLinearMap).mkContinuous a⁻¹ (by
      intro v
      change ‖E.symm v‖ ≤ a⁻¹ * ‖v‖
      rw [le_inv_mul_iff₀ ha]
      have h : a * ‖E.symm v‖ ≤ ‖L (E.symm v)‖ := k.lower a _
      rwa [LinearEquiv.ofInjective_symm_apply] at h)
  have rd : DenseRange (LinearMap.range L).subtypeL := by
    apply denseRange_subtype_val.mpr
    exact dense
  let R := f.extend (LinearMap.range L).subtypeL rd
    isUniformEmbedding_subtype_val.isUniformInducing
  have eq (x : D) : R (L x) = (x : H) := by
    change R ((LinearMap.range L).subtypeL (E x)) = (x : H)
    rw [show R = _ from rfl, ContinuousLinearMap.extend_eq]
    exact congrArg Subtype.val (E.symm_apply_apply x)
  refine ⟨R,ha,dense,eq,fun v => ?_⟩
  refine dense.induction_on v (isClosed_le (by fun_prop) (by fun_prop)) (fun x => ?_)
  rw [eq, Submodule.norm_coe]
  exact k.lower a x

theorem D3.Inverse.identity (p : Inverse T a R) (q : Inverse T b U) (y : H) :
    U (y + ((b-a : ℝ) : ℂ) • R y) = R y := by
  refine p.dense.induction_on y (isClosed_eq (by fun_prop) (by fun_prop)) (fun x => ?_)
  rw [p.undo, ← Submodule.coe_smul, ← Submodule.coe_add,
    show shift a T x + ((b-a : ℝ) : ℂ) • x = shift b T x by
      rw [shift_apply,shift_apply,Complex.ofReal_sub,sub_smul]; abel, q.undo]

theorem D3.Inverse.pair (k : Skew T) (p : Inverse T a R) (q : Inverse (-T) a U)
    (v w : H) : ⟪R v, w⟫_ℂ = ⟪v, U w⟫_ℂ := by
  refine p.dense.induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) (fun x => ?_)
  refine q.dense.induction_on w (isClosed_eq (by fun_prop) (by fun_prop)) (fun y => ?_)
  rw [p.undo, q.undo]
  change ⟪x, shift a (-T) y⟫_ℂ = ⟪shift a T x, y⟫_ℂ
  rw [shift_apply, shift_apply, inner_add_right, inner_add_left, inner_smul_left,
    inner_smul_right, LinearMap.neg_apply, inner_neg_right, k x y, Complex.conj_ofReal]

theorem D3.Inverse.injective (s : Scale N) (k : Skew T)
    (p : Inverse T a R) (q : Inverse (-T) a U) : Function.Injective R := by
  intro x y h
  apply s.dense.eq_of_inner_left
  intro v
  rw [← q.undo v, ← p.pair k q, ← p.pair k q, h]

/-- Graph in H × H. The closure always uses the ambient topology. -/
def D3.graph (F : Module.End ℂ D) : Submodule ℂ (H × H) :=
  LinearMap.range (D.subtype.prod (D.subtype.comp F))

def D3.FieldsBounded (N F : Module.End ℂ D) : Prop :=
  ∃ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : D, ‖F x‖ ≤ C * ‖(N ^ m) x‖

def D3.Preserves (F : Module.End ℂ D) (R : H →L[ℂ] H) : Prop :=
  ∀ z ∈ (D3.graph F).topologicalClosure, (R z.1, R z.2) ∈ (D3.graph F).topologicalClosure

variable {F : Module.End ℂ D}

theorem D3.graph_density (s : Scale N) (m : ℕ) {C : ℝ} (hc : 0 ≤ C)
    (cost : ∀ x : D, ‖F x‖ ≤ C * ‖(N ^ m) x‖)
    {X : Module.End ℂ D} (hd : WeightedDense N X m) :
    (D3.graph F).topologicalClosure ≤
      (LinearMap.range ((D.subtype.prod (D.subtype.comp F)).comp X)).topologicalClosure := by
  refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_topologicalClosure _)
  rintro _ ⟨v,rfl⟩
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨_, ⟨x,rfl⟩,hx⟩ := Metric.mem_closure_iff.mp (hd ((N ^ m) v : H))
    (ε/(1+C)) (by positivity)
  rw [dist_eq_norm, ← Submodule.coe_sub, Submodule.norm_coe, ← map_sub,
    lt_div_iff₀ (by positivity)] at hx
  refine ⟨_, ⟨x,rfl⟩, ?_⟩
  change dist ((v : H),(F v : H)) ((X x : H),(F (X x) : H)) < ε
  rw [dist_eq_norm, Prod.norm_def]
  simp only [Prod.fst_sub, Prod.snd_sub, ← Submodule.coe_sub, Submodule.norm_coe, ← map_sub]
  exact max_lt (s.powers m (v - X x) |>.trans_lt
    (by nlinarith [norm_nonneg ((N ^ m) (v - X x))]))
    ((cost _).trans_lt (by nlinarith [norm_nonneg ((N ^ m) (v - X x))]))

theorem D3.Inverse.graph (s : Scale N) (p : Inverse T a R)
    (comm : Commute F T) (m : ℕ) {C : ℝ} (hc : 0 ≤ C)
    (cost : ∀ x : D, ‖F x‖ ≤ C * ‖(N ^ m) x‖)
    (hd : WeightedDense N (shift a T) m) : Preserves F R := by
  intro z hz
  let V := R.prodMap R
  have closed : IsClosed (V ⁻¹' (D3.graph F).topologicalClosure) :=
    (Submodule.isClosed_topologicalClosure _).preimage V.continuous
  refine closure_minimal ?_ closed (graph_density s m hc cost hd hz)
  rintro _ ⟨x,rfl⟩
  change (R (shift a T x), R (F (shift a T x))) ∈ (D3.graph F).topologicalClosure
  have h : F (shift a T x) = shift a T (F x) := by
    rw [shift_apply, shift_apply, map_add, map_smul, ← Module.End.mul_apply F T, comm.eq]
    rfl
  rw [h, p.undo, p.undo]
  exact (D3.graph F).le_topologicalClosure ⟨x,rfl⟩

/-- Move down the positive real resolvent axis. No common growth order
for all the generating fields is needed. -/
theorem D3.Inverse.transport (p : Inverse T a R) (q : Inverse T b U)
    (hab : a ≤ b) (hU : Preserves F U) : Preserves F R := by
  intro z hz
  let w := (R z.1, R z.2)
  let M := (D3.graph F).topologicalClosure
  let c := (b-a)/b
  have hb := q.positive
  have hc : 0 ≤ c := div_nonneg (sub_nonneg.mpr hab) hb.le
  have hl : c < 1 := (div_lt_one hb).mpr (by linarith [p.positive])
  have step (v : H × H) (hv : v ∈ M) :
      ∃ u ∈ M, ‖w - u‖ ≤ c * ‖w - v‖ := by
    refine ⟨_, hU _ (M.add_mem hz (M.smul_mem ((b-a : ℝ) : ℂ) hv)), ?_⟩
    have h (x y : H) : ‖R x - U (x + ((b-a : ℝ) : ℂ) • y)‖ ≤ c * ‖R x - y‖ := by
      rw [show c * ‖R x - y‖ = ((b-a)*‖R x-y‖)/b by rw [div_mul_eq_mul_div],
        le_div_iff₀ hb, mul_comm _ b]
      nth_rw 1 [← p.identity q x]
      rw [← map_sub, add_sub_add_left_eq_sub, ← smul_sub]
      refine (q.bound _).trans ?_
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hab)]
    rw [Prod.norm_def, Prod.norm_def]
    exact max_le ((h z.1 v.1).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hc))
      ((h z.2 v.2).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hc))
  have appro (n : ℕ) : ∃ u ∈ M, ‖w-u‖ ≤ c^n * ‖w‖ := by
    induction n with
    | zero => exact ⟨0,M.zero_mem,by simp⟩
    | succ n ih =>
      obtain ⟨v,hv,h⟩ := ih
      obtain ⟨u,hu,e⟩ := step v hv
      rw [pow_succ', mul_assoc]
      exact ⟨u,hu,e.trans (mul_le_mul_of_nonneg_left h hc)⟩
  change w ∈ M
  apply (Submodule.isClosed_topologicalClosure _).closure_subset
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hc hl).mul_const ‖w‖
  rw [zero_mul] at hlim
  obtain ⟨n,hn⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  obtain ⟨u,hu,e⟩ := appro n
  exact ⟨u,hu,by rw [dist_eq_norm]; exact e.trans_lt hn⟩

theorem D3.Inverse.preserves [CompleteSpace H] (p : Inverse T a R)
    (s : Scale N) (r : D3.Regular N T) (k : Skew T) (comm : Commute F T)
    (hF : FieldsBounded N F) : Preserves F R := by
  obtain ⟨m,C,hc,cost⟩ := hF
  obtain ⟨b,hb,bd⟩ := dense_shift s r k 0
  obtain ⟨d,_,dd⟩ := dense_shift s r k m
  let t := max (max a b) d
  have hbt : b ≤ t := (le_max_right _ _).trans (le_max_left _ _)
  obtain ⟨U,q⟩ := inverse_exists k (hb.trans_le hbt) (bd t hbt)
  exact p.transport q ((le_max_left _ _).trans (le_max_left _ _))
    (q.graph s comm m hc cost (dd _ (le_max_right _ _)))

theorem D3.Skew.neg (k : Skew T) : Skew (-T) := by
  intro x y
  rw [LinearMap.neg_apply, LinearMap.neg_apply, inner_neg_left, inner_neg_right, k x y]

theorem D3.Regular.neg (r : D3.Regular N T) : D3.Regular N (-T) := by
  have e (j : ℕ) : (bracket N)^[j] (-T) = -((bracket N)^[j] T) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      let Z := (bracket N)^[j] T
      change N * (-Z) - (-Z) * N = -(N * Z - Z * N)
      apply LinearMap.ext
      intro x
      simp only [LinearMap.sub_apply, LinearMap.neg_apply, Module.End.mul_apply, map_neg]
      abel
  intro j
  simpa only [e, LinearMap.neg_apply, norm_neg] using r j

/-- Membership in the algebra generated by the closed smears. Any
bounded map reducing every generating graph is in its commutant. -/
def D3.Generated [CompleteSpace H] (fields : Set (Module.End ℂ D)) (B : H →L[ℂ] H) : Prop :=
  ∀ R : H →L[ℂ] H,
    (∀ F ∈ fields, Preserves F R ∧ Preserves F (ContinuousLinearMap.adjoint R)) →
    Commute R B

/-- Strong locality from commutation just on smooth vectors. -/
theorem D3.commute_generated [CompleteSpace H] (s : Scale N) (r : D3.Regular N T)
    (k : Skew T) {fields : Set (Module.End ℂ D)} {B : H →L[ℂ] H}
    {Y : Module.End ℂ D} (read : ∀ x : D, B x = (Y x : H))
    (gen : Generated fields B) (cost : ∀ F ∈ fields, FieldsBounded N F)
    (comm : ∀ F ∈ fields, Commute F T) : Commute Y T := by
  obtain ⟨a,ha,ad⟩ := dense_shift s r k 0
  obtain ⟨b,_,bd⟩ := dense_shift s r.neg k.neg 0
  let t := max a b
  have ht : 0 < t := ha.trans_le (le_max_left _ _)
  obtain ⟨R,p⟩ := inverse_exists k ht (ad t (le_max_left _ _))
  obtain ⟨U,q⟩ := inverse_exists k.neg ht (bd t (le_max_right _ _))
  have adj : ContinuousLinearMap.adjoint R = U := by
    ext x
    apply ext_inner_left ℂ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_right, p.pair k q]
  have he : Commute R B := gen R fun F hf => by
    rw [adj]
    exact ⟨p.preserves s r k (comm F hf) (cost F hf),
      q.preserves s r.neg k.neg (comm F hf).neg_right (cost F hf)⟩
  have eq (x : D) : Y (shift t T x) = shift t T (Y x) := by
    apply Subtype.ext
    apply p.injective s k q
    rw [← read, ← ContinuousLinearMap.mul_apply, he.eq, ContinuousLinearMap.mul_apply,
      p.undo, p.undo, read]
  change Y * T = T * Y
  apply LinearMap.ext
  intro x
  have h := eq x
  rw [shift_apply, shift_apply, map_add, map_smul] at h
  exact add_left_cancel h

/-! ## Graded commutators on the common domain -/

def D3.Sym (A : Module.End ℂ D) : Prop := ∀ x y, ⟪A x,y⟫_ℂ = ⟪x,A y⟫_ℂ

structure D3.Parity (N Γ : Module.End ℂ D) : Prop where
  symm : D3.Sym Γ
  inv : Γ * Γ = 1
  energy : Commute N Γ

variable {Γ A B Q : Module.End ℂ D}

theorem D3.Parity.isometry (g : Parity N Γ) (x : D) : ‖Γ x‖ = ‖x‖ := by
  have e := g.symm x (Γ x)
  rw [← Module.End.mul_apply, g.inv, Module.End.one_apply] at e
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by rw [← self_re, ← self_re, e])

theorem D3.skew_bracket (hq : D3.Sym Q) (ha : D3.Sym A) : Skew (bracket Q A) := by
  intro x y
  simp only [bracket, LinearMap.sub_apply, Module.End.mul_apply, inner_sub_left,
    inner_sub_right, hq _ _, ha _ _, neg_sub]

def D3.twist (Γ Q A : Module.End ℂ D) := Complex.I • (Γ * bracket Q A)

theorem D3.twist_skew (g : Parity N Γ) (hq : D3.Sym Q) (ha : D3.Sym A)
    (odd : Γ * Q = -(Q * Γ)) (even : Commute Γ A) : Skew (twist Γ Q A) := by
  have he : Γ * bracket Q A = -(bracket Q A * Γ) := by
    have hq' (x : D) : Γ (Q x) = -Q (Γ x) :=
      LinearMap.congr_fun odd x
    have ha' (x : D) : Γ (A x) = A (Γ x) := LinearMap.congr_fun even.eq x
    apply LinearMap.ext
    intro x
    simp only [bracket, LinearMap.sub_apply, LinearMap.neg_apply, Module.End.mul_apply,
      map_sub, hq', ha', map_neg]
    abel
  intro x y
  unfold twist
  rw [LinearMap.smul_apply, LinearMap.smul_apply, inner_smul_left, inner_smul_right,
    Complex.conj_I, Module.End.mul_apply, g.symm, skew_bracket hq ha,
    ← Module.End.mul_apply, he, LinearMap.neg_apply, inner_neg_right]
  ring

/-- A time derivative may be moved through the parity and charge factors. -/
theorem D3.twist_time (g : Parity N Γ) (comm : Commute N Q) (j : ℕ) :
    (bracket N)^[j] (twist Γ Q A) = twist Γ Q ((bracket N)^[j] A) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    let Z := (bracket N)^[j] A
    have h : bracket N (bracket Q Z) = bracket Q (bracket N Z) := by
      simp only [bracket, mul_sub, sub_mul, ← mul_assoc]
      rw [comm.eq, mul_assoc Z N Q, comm.eq, ← mul_assoc]
      abel
    change bracket N (twist Γ Q Z) = twist Γ Q (bracket N Z)
    rw [twist, twist, ← h]
    unfold bracket
    rw [mul_smul_comm, smul_mul_assoc, ← mul_assoc N Γ, g.energy.eq,
      mul_assoc Γ N, mul_assoc Γ, mul_sub Γ, smul_sub]

/-- Only the first two bounds enter the final constant. Higher orders
are used to pass from generators to the remote algebra. -/
def D3.SmoothCost (N A : Module.End ℂ D) (c : ℕ → ℝ) : Prop :=
  ∀ j : ℕ, ∀ x : D, ‖(bracket N)^[j] A x‖ ≤ c j * ‖x‖

def D3.cost (c : ℕ → ℝ) := 8 * (c 1 + c 0) + 8 * c 0

theorem D3.variation_cost (s : Scale N) (hq : ∀ x, ‖Q x‖ ≤ 8 * ‖N x‖)
    {c : ℕ → ℝ} (hc : ∀ j, 0 ≤ c j) (ha : SmoothCost N A c) (x : D) :
    ‖bracket Q A x‖ ≤ cost c * ‖N x‖ := by
  have hx : ‖N (A x)‖ ≤ (c 1 + c 0) * ‖N x‖ := by
    have he : N (A x) = bracket N A x + A (N x) := (sub_add_cancel _ _).symm
    rw [he, add_mul]
    exact (norm_add_le _ _).trans (add_le_add
      ((ha 1 x).trans (mul_le_mul_of_nonneg_left (s.expand x) (hc 1))) (ha 0 _))
  change ‖Q (A x) - A (Q x)‖ ≤ _
  rw [cost, add_mul, mul_assoc, mul_assoc 8, mul_left_comm 8 (c 0)]
  exact (norm_sub_le _ _).trans (add_le_add
    ((hq _).trans (mul_le_mul_of_nonneg_left hx (by norm_num)))
    ((ha 0 _).trans (mul_le_mul_of_nonneg_left (hq x) (hc _))))

theorem D3.twist_regular (s : Scale N) (g : Parity N Γ) (comm : Commute N Q)
    (hq : ∀ x, ‖Q x‖ ≤ 8 * ‖N x‖) {c : ℕ → ℝ} (hc : ∀ j, 0 ≤ c j)
    (ha : SmoothCost N A c) : D3.Regular N (twist Γ Q A) := by
  intro j
  let d := fun k => c (k + j)
  have hn (k) : 0 ≤ d k := hc _
  have hb : SmoothCost N ((bracket N)^[j] A) d := by
    intro k x
    simpa only [Function.iterate_add_apply, d] using ha (k+j) x
  refine ⟨cost d, by unfold cost; have := hn 1; have := hn 0; positivity, fun x => ?_⟩
  rw [twist_time g comm, twist, LinearMap.smul_apply, norm_smul, Complex.norm_I,
    one_mul, Module.End.mul_apply, g.isometry]
  exact variation_cost s hq hn hb x

/-- A generating field and its local supersymmetry variation are both
remote from A. The sign is +1 for an even field and -1 for an odd one. -/
def D3.Remote (Γ Q A F : Module.End ℂ D) : Prop :=
  ∃ z : ℂ, (z = 1 ∨ z = -1) ∧ F * Γ = z • (Γ * F) ∧ Commute A F ∧
    Commute A (Q * F - z • (F * Q))

theorem D3.Remote.commute (h : Remote Γ Q A F) : Commute F (twist Γ Q A) := by
  obtain ⟨z,_,sign,af,av⟩ := h
  have eq := av.eq
  rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, ← mul_assoc A F, af.eq,
    mul_assoc F A, mul_assoc F Q, mul_assoc Q F, ← af.eq] at eq
  have hbr : z • (F * bracket Q A) = bracket Q A * F := by
    rw [bracket, mul_sub, smul_sub, sub_mul, mul_assoc Q A, mul_assoc A Q]
    apply sub_eq_zero.mp
    rw [← sub_eq_zero] at eq
    convert eq using 1
    abel
  change F * twist Γ Q A = twist Γ Q A * F
  rw [twist, mul_smul_comm, smul_mul_assoc, ← mul_assoc, sign, smul_mul_assoc,
    mul_assoc Γ, ← mul_smul_comm, hbr, mul_assoc Γ]

theorem D3.first_locality [CompleteSpace H] (s : Scale N) (g : Parity N Γ)
    (comm : Commute N Q) (hq : ∀ x, ‖Q x‖ ≤ 8 * ‖N x‖)
    (sq : D3.Sym Q) (sa : D3.Sym A) (odd : Γ * Q = -(Q * Γ))
    (ea : Commute Γ A) (eb : Commute Γ B)
    {c : ℕ → ℝ} (hc : ∀ j, 0 ≤ c j) (ha : SmoothCost N A c)
    {fields : Set (Module.End ℂ D)} {U : H →L[ℂ] H}
    (read : ∀ x : D, U x = (B x : H)) (gen : Generated fields U)
    (bounds : ∀ F ∈ fields, FieldsBounded N F)
    (remote : ∀ F ∈ fields, Remote Γ Q A F) : Commute B (bracket Q A) := by
  have e := (commute_generated s (twist_regular s g comm hq hc ha)
    (twist_skew g sq sa odd ea) read gen bounds fun F hf => (remote F hf).commute).eq
  rw [twist, mul_smul_comm, smul_mul_assoc, ← mul_assoc B, ← eb.eq, mul_assoc Γ,
    mul_assoc Γ] at e
  have hx := congrArg (fun X : Module.End ℂ D => Γ * X)
    (smul_right_injective _ Complex.I_ne_zero e)
  change Γ * (Γ * (B * bracket Q A)) = Γ * (Γ * (bracket Q A * B)) at hx
  rw [← mul_assoc Γ Γ, ← mul_assoc Γ Γ, g.inv, one_mul, one_mul] at hx
  exact hx

theorem D3.second_locality (h : Commute B (bracket Q A))
    (d : Commute B (bracket (Q * Q) A)) :
    bracket Q A * bracket Q B + bracket Q B * bracket Q A = 0 := by
  let V := bracket Q A
  have id : bracket (Q * Q) A = Q * V + V * Q := by
    simp only [V, bracket, mul_sub, sub_mul, mul_assoc]
    abel
  have hd := d.eq
  rw [id, mul_add, add_mul] at hd
  have he : B * V = V * B := h.eq
  change V * bracket Q B + bracket Q B * V = 0
  rw [bracket, mul_sub, sub_mul, ← mul_assoc V Q, ← mul_assoc V B, ← he,
    mul_assoc Q B, he, ← mul_assoc Q V, mul_assoc B Q]
  rw [← mul_assoc B V, he, ← sub_eq_zero] at hd
  convert (neg_eq_zero.mpr hd) using 1
  abel

/-- Locality of a translation derivative follows by uniqueness of a
scalar derivative. No differentiation in the graph topology is used. -/
theorem D3.derivative_local (A : Spacetime → Module.End ℂ D) {x v : Spacetime}
    (hb : D3.Sym B) (near : ∀ᶠ t : ℝ in 𝓝 0, Commute B (A (x + t • v)))
    (der : ∀ u w : D, HasLineDerivAt ℝ (fun z => ⟪u,A z w⟫_ℂ)
      (Complex.I * ⟪u,bracket T (A x) w⟫_ℂ) x v) :
    Commute B (bracket T (A x)) := by
  change B * bracket T (A x) = bracket T (A x) * B
  apply LinearMap.ext
  intro w
  apply ext_inner_left ℂ
  intro u
  rw [Module.End.mul_apply, Module.End.mul_apply, ← hb]
  apply mul_left_cancel₀ Complex.I_ne_zero
  have h := der (B u) w
  have h' := der u (B w)
  unfold HasLineDerivAt at h h'
  refine HasDerivAt.unique h (h'.congr_of_eventuallyEq ?_)
  filter_upwards [near] with t ht
  rw [hb, ← Module.End.mul_apply, ht.eq]
  rfl

/-- The real parts of the off-diagonal Gram entries vanish by skew
symmetry and spacelike anticommutation. -/
theorem D3.odd_sum {ι : Type*} [Fintype ι] (V : ι → Module.End ℂ D)
    (sk : ∀ i, Skew (V i))
    (anti : ∀ i j, i ≠ j → V i * V j + V j * V i = 0)
    (v : D) {M : ℝ} (bound : ∀ i, ‖V i v‖ ≤ M) :
    ‖∑ i, V i v‖ ^ 2 ≤ (Fintype.card ι : ℝ) * M ^ 2 := by
  classical
  have cross (i j : ι) (hne : i ≠ j) : (⟪V i v,V j v⟫_ℂ).re = 0 := by
    have he : ⟪V i v,V j v⟫_ℂ + ⟪V j v,V i v⟫_ℂ = 0 := by
      rw [sk i, sk j, ← neg_add, ← inner_add_right, ← Module.End.mul_apply,
        ← Module.End.mul_apply, ← LinearMap.add_apply, anti i j hne, LinearMap.zero_apply,
        inner_zero_right, neg_zero]
    rw [← inner_conj_symm (V j v) (V i v)] at he
    have h := congrArg Complex.re he
    simp only [Complex.add_re, Complex.conj_re, Complex.zero_re] at h
    linarith
  rw [← self_re, sum_inner]
  simp only [inner_sum, Complex.re_sum]
  calc
    _ = ∑ i, ‖V i v‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single i (fun j _ h => cross i j h.symm) (by simp), self_re]
    _ ≤ ∑ _i : ι, M ^ 2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (bound i) _
    _ = _ := by simp

/-! ## The four null generators in the ordered Pauli basis -/

def D3.weight (S : Superalgebra D) := 1 + S.P 0

theorem D3.weight_expand (S : Superalgebra D) (x : D) : ‖x‖ ≤ ‖weight S x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  have h := (Complex.re_le_norm ⟪x,weight S x⟫_ℂ).trans (norm_inner_le_norm _ _)
  rw [weight, LinearMap.add_apply, Module.End.one_apply, inner_add_right, Complex.add_re,
    self_re] at h
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hx)
  rw [weight, LinearMap.add_apply, Module.End.one_apply]
  linarith [S.positive x]

theorem D3.weight_sym (S : Superalgebra D) (hs : D3.Sym (S.P 0)) :
    D3.Sym (weight S) := by
  intro x y
  simp only [weight,LinearMap.add_apply,Module.End.one_apply,inner_add_left,
    inner_add_right,hs _ _]

theorem D3.weight_reduce (S : Superalgebra D) {P : ℝ → H →L[ℂ] H}
    (p : EnergyCut (S.P 0) P) {e : ℝ} (he : 0 ≤ e) (x : D) :
    p.core he (weight S x) = weight S (p.core he x) := by
  apply Subtype.ext
  change P e (weight S x) = _
  simp only [weight,LinearMap.add_apply,Module.End.one_apply,Submodule.coe_add,
    map_add,p.reduce e he]
  rfl

theorem D3.power_reduce (S : Superalgebra D) {P : ℝ → H →L[ℂ] H}
    (p : EnergyCut (S.P 0) P) {e : ℝ} (he : 0 ≤ e) (x : D) (j : ℕ) :
    p.core he ((weight S ^ j) x) = (weight S ^ j) (p.core he x) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ',Module.End.mul_apply,weight_reduce,ih,Module.End.mul_apply]

theorem D3.weight_dense [CompleteSpace H] (S : Superalgebra D)
    {P : ℝ → H →L[ℂ] H} (p : EnergyCut (S.P 0) P) (hs : D3.Sym (S.P 0))
    (total : ∀ y : H, (∀ E, 0 ≤ E → P E y = 0) → y = 0) (j : ℕ) :
    DenseRange fun x : D => ((weight S ^ j) x : H) := by
  have hz : ∀ m : ℕ, ∀ y : H, (∀ x : D, ⟪y,((weight S ^ m) x : H)⟫_ℂ = 0) → y = 0 := by
    intro m
    induction m with
    | zero =>
      intro y h
      exact S.dense.eq_zero_of_inner_left (fun x => h x)
    | succ m ih =>
      intro y h
      apply total
      intro E hE
      have t : (weight S (p.core hE y) : H) = 0 := by
        apply ih
        intro x
        change ⟪weight S (p.core hE y),(weight S ^ m) x⟫_ℂ = 0
        rw [weight_sym S hs,← Module.End.mul_apply,← pow_succ']
        change ⟪P E y,((weight S ^ (m+1)) x : H)⟫_ℂ = 0
        rw [p.hermitian E hE]
        change ⟪y,(p.core hE ((weight S ^ (m+1)) x) : H)⟫_ℂ = 0
        rw [power_reduce,h]
      have b := weight_expand S (p.core hE y)
      have he : weight S (p.core hE y) = 0 := Subtype.ext t
      rw [he,norm_zero] at b
      exact congrArg Subtype.val (norm_le_zero_iff.mp b)
  let L : D →ₗ[ℂ] H := D.subtype.comp (weight S ^ j)
  change Dense (LinearMap.range L : Set H)
  rw [Submodule.dense_iff_topologicalClosure_eq_top,Submodule.topologicalClosure_eq_top_iff]
  exact eq_bot_iff.mpr fun y hy => (Submodule.mem_bot ℂ).mpr
    (hz j y fun x => (Submodule.mem_orthogonal' _ _).mp hy _ ⟨x,rfl⟩)

def D3.realCharge (S : Superalgebra D) (z w : ℂ) :=
  (z • S.Q 0 + w • S.Q 1) + (conj z • S.bar 0 + conj w • S.bar 1)

theorem D3.charge_sym (S : Superalgebra D) (z w : ℂ) : D3.Sym (realCharge S z w) := by
  intro x y
  simp only [realCharge, LinearMap.add_apply, LinearMap.smul_apply, inner_add_left,
    inner_add_right, inner_smul_left, inner_smul_right, S.adj, S.adj_bar,
    starRingEnd_self_apply]
  abel

theorem D3.charge_time (S : Superalgebra D) (z w : ℂ) :
    Commute (weight S) (realCharge S z w) := by
  unfold weight realCharge
  refine (Commute.one_left _).add_left ?_
  exact ((S.commQ 0 0).smul_right z |>.add_right ((S.commQ 0 1).smul_right w)).add_right
    (((S.commBar 0 0).smul_right _).add_right ((S.commBar 0 1).smul_right _))

theorem D3.charge_from_components (S : Superalgebra D) {z w : ℂ}
    (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) (x : D) {L : ℝ}
    (h : ∀ i, ‖S.Q i x‖ ≤ L ∧ ‖S.bar i x‖ ≤ L) :
    ‖realCharge S z w x‖ ≤ 4 * L := by
  have aux (v : D) {c : ℂ} (hc : ‖c‖ ≤ 1) (hv : ‖v‖ ≤ L) : ‖c • v‖ ≤ L := by
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans hv
  simp only [realCharge, LinearMap.add_apply, LinearMap.smul_apply]
  rw [show 4 * L = (L+L)+(L+L) by ring]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (aux _ hz (h 0).1) (aux _ hw (h 1).1)))
    ((norm_add_le _ _).trans (add_le_add (aux _ (by simpa using hz) (h 0).2)
      (aux _ (by simpa using hw) (h 1).2))))

theorem D3.charge_scale (S : Superalgebra D) {z w : ℂ}
    (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) (x : D) :
    ‖realCharge S z w x‖ ≤ 8 * ‖weight S x‖ := by
  rw [show 8 * ‖weight S x‖ = 4 * (2 * ‖weight S x‖) by ring]
  apply charge_from_components S hz hw x
  intro i
  have hb := (Complex.re_le_norm ⟪x,weight S x⟫_ℂ).trans ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (weight_expand S x) (norm_nonneg _)))
  have he : (⟪x,weight S x⟫_ℂ).re = ‖x‖^2 + (⟪x,S.P 0 x⟫_ℂ).re := by
    rw [weight, LinearMap.add_apply, Module.End.one_apply, inner_add_right, Complex.add_re, self_re]
  rw [he] at hb
  have h := S.component x i
  constructor <;> apply le_of_sq_le_sq _ (by positivity) <;>
    nlinarith [sq_nonneg ‖S.Q i x‖, sq_nonneg ‖S.bar i x‖, sq_nonneg ‖x‖]

variable {P : ℝ → H →L[ℂ] H} {e : ℝ}

theorem D3.charge_band (S : Superalgebra D) (p : EnergyCut (S.P 0) P)
    {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) (he : 0 ≤ e) (v : H) :
    ‖realCharge S z w (p.core he v)‖ ≤ 8 * Real.sqrt e * ‖v‖ := by
  rw [show 8 * Real.sqrt e * ‖v‖ = 4 * (2 * Real.sqrt e * ‖v‖) by ring]
  exact charge_from_components S hz hw _ fun i => S.on_cut p he i v

private theorem nil_sum (Q : Fin 2 → Module.End ℂ D)
    (h : ∀ i j, Q i * Q j + Q j * Q i = 0) (z w : ℂ) :
    (z • Q 0 + w • Q 1) * (z • Q 0 + w • Q 1) = 0 := by
  have diag (i) : Q i * Q i = 0 := by
    apply smul_right_injective _ (show (2 : ℂ) ≠ 0 by norm_num)
    change (2 : ℂ) • (Q i * Q i) = (2 : ℂ) • (0 : Module.End ℂ D)
    rw [smul_zero, two_smul, h]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, diag,
    smul_zero, zero_add, add_zero]
  rw [mul_comm w z, ← smul_add, h, smul_zero]

theorem D3.charge_square (S : Superalgebra D) (z w : ℂ) :
    realCharge S z w * realCharge S z w =
      (z * conj z) • (2 : ℂ) • (S.P 0 + S.P 3) +
      (z * conj w) • (2 : ℂ) • (S.P 1 - Complex.I • S.P 2) +
      (w * conj z) • (2 : ℂ) • (S.P 1 + Complex.I • S.P 2) +
      (w * conj w) • (2 : ℂ) • (S.P 0 - S.P 3) := by
  unfold realCharge
  rw [add_mul, mul_add, nil_sum _ S.qq, zero_add, mul_add (_ + _) (_ + _) (_ + _),
    nil_sum _ S.bb, add_zero]
  have e00 := S.mixed 0 0
  have e01 := S.mixed 0 1
  have e10 := S.mixed 1 0
  have e11 := S.mixed 1 1
  simp only [bispinor, if_true, if_false, show (0 : Fin 2) ≠ 1 by decide,
    show (1 : Fin 2) ≠ 0 by decide] at e00 e01 e10 e11
  rw [← e00, ← e01, ← e10, ← e11]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  module

def D3.coord (i : Fin 4) : Spacetime := fun j => if i = j then 1 else 0

def D3.momentum (S : Superalgebra D) (v : Spacetime) : Module.End ℂ D :=
  ∑ i, (v i : ℂ) • S.P i

/-- Each directional estimate will be used just on these four rays. -/
def D3.NullRay (S : Superalgebra D) (v : Spacetime) : Prop :=
  ∃ z w : ℂ, ‖z‖ ≤ 1 ∧ ‖w‖ ≤ 1 ∧ realCharge S z w * realCharge S z w = momentum S v

theorem D3.null_frame (S : Superalgebra D) :
    NullRay S ((2:ℝ) • (coord 0 + coord 3)) ∧
    NullRay S ((2:ℝ) • (coord 0 - coord 3)) ∧
    NullRay S ((4:ℝ) • (coord 0 + coord 1)) ∧
    NullRay S ((4:ℝ) • (coord 0 - coord 2)) := by
  refine ⟨⟨1,0,by simp,by simp,?_⟩,⟨0,1,by simp,by simp,?_⟩,
    ⟨1,1,by simp,by simp,?_⟩,⟨1,Complex.I,by simp,by simp,?_⟩⟩
  all_goals
    rw [charge_square, momentum, Fin.sum_univ_four]
    simp (config := { decide := true }) only [coord, Pi.smul_apply, Pi.add_apply, Pi.sub_apply,
      if_true, if_false, smul_eq_mul]
    norm_num [Complex.conj_I, smul_add, smul_sub, smul_smul, Complex.I_mul_I]
  all_goals match_scalars <;> ring_nf <;> norm_num [Complex.I_sq]

theorem D3.frame_bound (S : Superalgebra D) (L : Spacetime →L[ℝ] ℂ) {M : ℝ}
    (hm : 0 ≤ M) (h : ∀ v, NullRay S v → ‖L v‖ ≤ M) : ‖L‖ ≤ 4 * M := by
  obtain ⟨a,b,c,d⟩ := null_frame S
  have ha := h _ a
  have hb := h _ b
  have hc := h _ c
  have hd := h _ d
  simp only [map_smul, map_add, map_sub, norm_smul] at ha hb hc hd
  norm_num at ha hb hc hd
  have h0 : 2 * ‖L (coord 0)‖ ≤ M := by
    have t := norm_add_le (L (coord 0) + L (coord 3)) (L (coord 0) - L (coord 3))
    rw [add_add_sub_cancel, ← two_smul ℝ, norm_smul] at t
    norm_num at t
    linarith
  apply four_partials L hm
  intro i
  change ‖L (coord i)‖ ≤ M
  fin_cases i
  · exact le_trans (by exact le_mul_of_one_le_left (norm_nonneg _) (by norm_num : (1:ℝ) ≤ 2)) h0
  · change ‖L (coord 1)‖ ≤ M
    have t := norm_sub_le (L (coord 0) + L (coord 1)) (L (coord 0))
    rw [add_sub_cancel_left] at t
    linarith
  · change ‖L (coord 2)‖ ≤ M
    have t := norm_sub_le (L (coord 0)) (L (coord 0) - L (coord 2))
    rw [sub_sub_cancel] at t
    linarith
  · change ‖L (coord 3)‖ ≤ M
    have t := norm_sub_le (L (coord 0) + L (coord 3)) (L (coord 0) - L (coord 3))
    rw [add_sub_sub_cancel, ← two_smul ℝ, norm_smul] at t
    norm_num at t
    linarith

/-! ## Cubic arrays and uniform oscillation

The array at level n has 4^n sites per side, so its population is
64^n. The comparison of two neighboring levels uses their product
average. Neither array is sampled as an approximation to an integral.
-/

abbrev D3.Cube (n : ℕ) := Fin 3 → Fin (4^n)

instance D3.cube_nonempty (n : ℕ) : Nonempty (Cube n) :=
  ⟨fun _ => ⟨0,by positivity⟩⟩

theorem D3.cube_card (n : ℕ) : (Fintype.card (Cube n) : ℝ) = 64 ^ n := by
  unfold Cube
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm n,
    pow_mul]
  norm_num

def D3.offset (d : ℝ) {n : ℕ} (i : Cube n) : Spacetime :=
  Fin.cons 0 (fun k : Fin 3 => d * (i k).val)

theorem D3.radius {d : ℝ} (hd : 0 ≤ d) {n : ℕ} (i : Cube n) :
    ‖offset d i‖ ≤ d * 4^n := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro k
  cases k using Fin.cases with
  | zero => simpa [offset] using (show 0 ≤ d * 4^n by positivity)
  | succ k =>
    simp only [offset, Fin.cons_succ, Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg hd (Nat.cast_nonneg _))]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (i k).isLt.le) hd

def D3.Apart (d : ℝ) (x y : Spacetime) : Prop :=
  x 0 = y 0 ∧ ∃ k : Fin 3, d ≤ |x k.succ - y k.succ|

theorem D3.offsets_apart {d : ℝ} (hd : 0 ≤ d) {n : ℕ} {i j : Cube n} (hne : i ≠ j)
    (x : Spacetime) : Apart d (x + offset d i) (x + offset d j) := by
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hne
  refine ⟨by simp [offset],k,?_⟩
  simp only [Pi.add_apply, offset, Fin.cons_succ, add_sub_add_left_eq_sub, ← mul_sub,
    abs_mul, abs_of_nonneg hd]
  refine le_mul_of_one_le_right hd ?_
  rcases lt_or_gt_of_ne hk with l | l
  · have h : ((i k).val : ℝ) + 1 ≤ (j k).val := by exact_mod_cast l
    exact le_trans (by linarith : (1:ℝ) ≤ -((i k).val - ((j k).val : ℝ))) (neg_le_abs _)
  · have h : ((j k).val : ℝ) + 1 ≤ (i k).val := by exact_mod_cast l
    exact le_trans (by linarith : (1:ℝ) ≤ ((i k).val : ℝ) - (j k).val) (le_abs_self _)

def D3.mean (n : ℕ) (g : Cube n → ℂ) : ℂ := ((64 : ℂ)^n)⁻¹ * ∑ i, g i

theorem D3.mean_const (n : ℕ) (z : ℂ) : D3.mean n (fun _ => z) = z := by
  have h : (Fintype.card (Cube n) : ℂ) = 64 ^ n := by exact_mod_cast cube_card n
  rw [D3.mean, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h, inv_mul_cancel_left₀
    (by norm_num)]

theorem D3.mean_sub (n : ℕ) (g f : Cube n → ℂ) :
    D3.mean n g - D3.mean n f = D3.mean n (fun i => g i - f i) := by
  rw [D3.mean, D3.mean, D3.mean, Finset.sum_sub_distrib, mul_sub]

theorem D3.mean_bound (n : ℕ) {g : Cube n → ℂ} {M : ℝ} (h : ∀ i, ‖g i‖ ≤ M) :
    ‖D3.mean n g‖ ≤ M := by
  rw [D3.mean, norm_mul, norm_inv, norm_pow]
  norm_num
  rw [inv_mul_le_iff₀ (by positivity)]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ => h i)).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, cube_card]

def D3.grid (d : ℝ) (f : Spacetime → ℂ) (n : ℕ) (x : Spacetime) : ℂ :=
  D3.mean n fun i => f (x + offset d i)

theorem D3.grid_zero (d : ℝ) (f : Spacetime → ℂ) (x : Spacetime) :
    grid d f 0 x = f x := by
  have h (i : Cube 0) : offset d i = 0 := by
    funext k
    cases k using Fin.cases with
    | zero => simp [offset]
    | succ k =>
      have ht : (i k).val < 1 := (i k).isLt
      simp [offset, show (i k).val = 0 by omega]
  simp only [grid, h, add_zero, mean_const]

theorem D3.grid_swap (d : ℝ) (f : Spacetime → ℂ) (n m : ℕ) (x : Spacetime) :
    grid d (grid d f n) m x = grid d (grid d f m) n x := by
  simp only [grid, D3.mean, ← Finset.mul_sum]
  rw [mul_left_comm, Finset.sum_comm]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [add_right_comm]

def D3.Difference (f : Spacetime → ℂ) (K : ℝ) : Prop :=
  ∀ x y, ‖f x - f y‖ ≤ K * ‖x - y‖

theorem D3.grid_error {f : Spacetime → ℂ} {d K : ℝ}
    (hd : 0 ≤ d) (hk : 0 ≤ K) (h : Difference f K)
    (n : ℕ) (x : Spacetime) : ‖f x - grid d f n x‖ ≤ K * (d * 4^n) := by
  unfold grid
  nth_rw 1 [← mean_const n (f x)]
  rw [mean_sub]
  refine mean_bound n (fun i => (h _ _).trans (mul_le_mul_of_nonneg_left ?_ hk))
  rw [norm_sub_rev, add_sub_cancel_left]
  exact D3.radius hd i

theorem D3.grid_step {f : Spacetime → ℂ} {d K : ℝ} (hd : 0 ≤ d) (hk : 0 ≤ K)
    (h : ∀ n, Difference (grid d f n) (K / 8^n)) (n : ℕ) (x : Spacetime) :
    ‖grid d f n x - grid d f (n+1) x‖ ≤ (5*d*K) * (1/2)^n := by
  let c := grid d (grid d f n) (n+1) x
  have a := grid_error hd (by positivity) (h n) (n+1) x
  have b := grid_error hd (by positivity) (h (n+1)) n x
  rw [grid_swap d f (n+1) n] at b
  refine (norm_sub_le_norm_sub_add_norm_sub _ c _).trans ?_
  rw [norm_sub_rev c]
  refine (add_le_add a b).trans ?_
  refine le_trans (b := (33/8*d*K) * (1/2)^n) (le_of_eq ?_)
    (mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hd hk]) (by positivity))
  rw [pow_succ, pow_succ, div_pow]
  have hp : (8:ℝ)^n = 4^n * 2^n := by rw [← mul_pow]; norm_num
  rw [hp]
  field_simp
  ring

/-- The tail is bounded by a geometric difference, including its endpoints. -/
theorem D3.grid_tail {f : Spacetime → ℂ} {d K : ℝ} (hd : 0 ≤ d) (hk : 0 ≤ K)
    (h : ∀ n, Difference (grid d f n) (K / 8^n)) (n m : ℕ) (x : Spacetime) :
    ‖grid d f n x - grid d f (n+m) x‖ ≤ 10*d*K*((1/2)^n-(1/2)^(n+m)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (grid d f (n+m) x) _).trans ?_
    refine (add_le_add ih (grid_step hd hk h (n+m) x)).trans_eq ?_
    rw [pow_succ]
    ring

theorem D3.grid_oscillation {f : Spacetime → ℂ} {d K : ℝ} (hd : 0 ≤ d) (hk : 0 ≤ K)
    (h : ∀ n, Difference (grid d f n) (K / 8^n)) (n : ℕ) (x y : Spacetime) :
    ‖grid d f n x - grid d f n y‖ ≤ 20*d*K*(1/2)^n := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/8) (by norm_num)).const_mul (K / 8^n)
  have hh := tendsto_const_nhds (x := 20*d*K*(1/2)^n) |>.add (ht.mul_const ‖x-y‖)
  rw [mul_zero, zero_mul, add_zero] at hh
  apply ge_of_tendsto hh
  filter_upwards with m
  have ex := grid_tail hd hk h n m x
  have ey := grid_tail hd hk h n m y
  rw [norm_sub_rev] at ey
  have ew := h (n+m) x y
  rw [show K / 8^(n+m) = K / 8^n * (1/8)^m by
    rw [pow_add, div_pow, one_pow]; field_simp] at ew
  refine (norm_sub_le_norm_sub_add_norm_sub _ (grid d f (n+m) x) _).trans ?_
  refine (add_le_add ex ((norm_sub_le_norm_sub_add_norm_sub _
    (grid d f (n+m) y) _).trans (add_le_add ew ey))).trans ?_
  have hn : 0 ≤ 20*d*K*(1/2)^(n+m) := by positivity
  linarith

theorem D3.choose_level {d e : ℝ} (hd : 0 < d) (he : 0 < e) :
    ∃ n : ℕ, (n = 0 ∨ 32*d*e*4^n ≤ 1) ∧
      Real.sqrt e * (1/2)^n ≤ Real.sqrt (128*d) * e := by
  have ex : ∃ n : ℕ, (n = 0 ∨ 32*d*e*4^n ≤ 1) ∧ 1 ≤ 128*d*e*4^n := by
    by_cases h : 1 ≤ 32*d*e
    · exact ⟨0,Or.inl rfl,by rw [pow_zero]; linarith⟩
    have hp : 0 < 32*d*e := by positivity
    obtain ⟨n,hl,hu⟩ := exists_nat_pow_near
      ((le_div_iff₀ hp).mpr (by linarith) : 1 ≤ 1/(32*d*e)) (by norm_num : (1:ℝ) < 4)
    rw [le_div_iff₀ hp, mul_comm] at hl
    rw [div_lt_iff₀ hp, pow_succ] at hu
    exact ⟨n,Or.inr hl,by linarith⟩
  obtain ⟨n,h,k⟩ := ex
  refine ⟨n,h, le_of_sq_le_sq ?_ (by positivity)⟩
  rw [mul_pow, mul_pow, Real.sq_sqrt he.le, Real.sq_sqrt (by positivity), ← pow_mul,
    mul_comm n, pow_mul, show ((1:ℝ)/2)^2 = 1/4 by norm_num, div_pow, one_pow,
    ← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left k he.le]

def D3.gridCost (d M : ℝ) := 20*d*M*Real.sqrt (128*d)

theorem D3.oscillation {d M K V : ℝ} {f : Spacetime → ℂ} (hd : 0 < d)
    (he : 0 < e) (hm : 0 ≤ M) (hk : 0 ≤ K) (hv : 0 ≤ V)
    (small : Difference f (8*e*K*V))
    (large : ∀ n, Difference (grid d f n) (M*Real.sqrt e*V / 8^n)) (x y : Spacetime) :
    ‖f x - f y‖ ≤ (K/2 + gridCost d M * e) * V := by
  obtain ⟨n,hn,hu⟩ := choose_level hd he
  have h (z : Spacetime) : ‖f z - grid d f n z‖ ≤ K/4*V := by
    rcases hn with h | h
    · rw [h, grid_zero, sub_self, norm_zero]
      positivity
    refine (grid_error hd.le (by positivity) small n z).trans ?_
    linarith [mul_le_mul_of_nonneg_right h (mul_nonneg hk hv)]
  have ha := h x
  have hb := h y
  rw [norm_sub_rev] at hb
  have hh := grid_oscillation hd.le (by positivity) large n x y
  refine (norm_sub_le_norm_sub_add_norm_sub _ (grid d f n x) _).trans ?_
  refine (add_le_add ha ((norm_sub_le_norm_sub_add_norm_sub _
    (grid d f n y) _).trans (add_le_add hh hb))).trans ?_
  unfold gridCost
  linarith [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 20*d*M*V)]

/-! ## Removing the translation-invariant part

All statements in this section concern bounded operators. The cutoff
does not commute through a local operator in the proof.
-/

/-- The strongly continuous translation representation and uniqueness
of the invariant line in the vacuum sector. -/
structure D3.Vacuum (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  Ω : H
  unit : ‖Ω‖ = 1
  U : Spacetime → H →L[ℂ] H
  strong : ∀ v, Continuous (fun x => U x v)
  zero : U 0 = 1
  add : ∀ x y, U (x+y) = U x * U y
  contract : ∀ x, ‖U x‖ ≤ 1
  adj : ∀ x v w, ⟪U x v,w⟫_ℂ = ⟪v,U (-x) w⟫_ℂ
  fixed : ∀ x, U x Ω = Ω
  unique : ∀ v, (∀ x, U x v = v) → ∃ z : ℂ, v = z • Ω

def D3.Vacuum.expect (V : Vacuum H) (A : H →L[ℂ] H) := ⟪V.Ω,A V.Ω⟫_ℂ

def D3.Vacuum.center (V : Vacuum H) (A : H →L[ℂ] H) :=
  A - V.expect A • (1 : H →L[ℂ] H)

def D3.Vacuum.translate (V : Vacuum H) (A : H →L[ℂ] H) (x : Spacetime) :=
  V.U x * A * V.U (-x)

theorem D3.Vacuum.orthogonal (V : Vacuum H) (A : H →L[ℂ] H) :
    ⟪V.Ω,V.center A V.Ω⟫_ℂ = 0 := by
  have h : ⟪V.Ω,V.Ω⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, V.unit]
    norm_num
  rw [center, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply, inner_sub_right, inner_smul_right, h, mul_one]
  exact sub_self _

theorem D3.Vacuum.orbit_zero [CompleteSpace H] (V : Vacuum H) {v : H}
    (hv : ⟪V.Ω,v⟫_ℂ = 0) :
    (0 : H) ∈ closure (convexHull ℝ (range (fun x => V.U x v))) := by
  letI := InnerProductSpace.rclikeToReal ℂ H
  let X := range fun x => V.U x v
  let Y := convexHull ℝ X
  let K := closure Y
  have sub : X ⊆ K := (subset_convexHull ℝ X).trans subset_closure
  have conv : Convex ℝ K := (convex_convexHull ℝ X).closure
  have ne : K.Nonempty := ⟨_,sub ⟨0,rfl⟩⟩
  have cl : IsClosed K := isClosed_closure
  obtain ⟨w,hw,hwmin⟩ := exists_norm_eq_iInf_of_complete_convex ne cl.isComplete conv 0
  have minimal {z : H} (hz : z ∈ K) : ‖w‖ ≤ ‖z‖ := by
    have ht : ‖0-w‖ ≤ ‖0-z‖ := hwmin.trans_le (ciInf_le
      ⟨0, Set.forall_mem_range.2 fun _ => norm_nonneg _⟩ (⟨z,hz⟩ : K))
    simpa using ht
  have inv (x : Spacetime) : V.U x w ∈ K := by
    have hsub : X ⊆ V.U x ⁻¹' K := by
      rintro _ ⟨y,rfl⟩
      exact sub ⟨x+y, by dsimp only; rw [V.add]; rfl⟩
    have hconv : Convex ℝ (V.U x ⁻¹' K) := conv.linear_preimage ((V.U x).restrictScalars ℝ).toLinearMap
    exact closure_minimal (convexHull_min hsub hconv) (cl.preimage (V.U x).continuous) hw
  have fx (x : Spacetime) : V.U x w = w := by
    have hm := minimal (conv (inv x) hw (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
    rw [← smul_add, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)] at hm
    have b := (V.U x).le_of_opNorm_le (V.contract x) w
    rw [one_mul] at b
    have h1 := pow_le_pow_left₀ (norm_nonneg _) b 2
    have h2 := pow_le_pow_left₀ (norm_nonneg _) hm 2
    have hp := parallelogram_law_with_norm ℂ (V.U x w) w
    exact sub_eq_zero.mp (norm_eq_zero.mp (by
      nlinarith [norm_nonneg (V.U x w - w)]))
  have hz : ⟪V.Ω,w⟫_ℂ = 0 := by
    let Z := {z : H | ⟪V.Ω,z⟫_ℂ = 0}
    have subz : X ⊆ Z := by
      rintro _ ⟨x,rfl⟩
      change ⟪V.Ω,V.U x v⟫_ℂ = 0
      rw [← neg_neg x, ← V.adj, V.fixed, hv]
    have cv : Convex ℝ Z := by
      intro a ha b hb p q _ _ _
      change ⟪V.Ω,a⟫_ℂ = 0 at ha
      change ⟪V.Ω,b⟫_ℂ = 0 at hb
      change ⟪V.Ω,p • a + q • b⟫_ℂ = 0
      rw [inner_add_right, ← Complex.coe_smul p, ← Complex.coe_smul q,
        inner_smul_right, inner_smul_right, ha, hb]
      simp
    exact closure_minimal (convexHull_min subz cv)
      (isClosed_eq (by fun_prop) continuous_const) hw
  obtain ⟨z,hz'⟩ := V.unique _ fx
  have h0 : w = 0 := by
    rw [hz'] at hz ⊢
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K, V.unit] at hz
    simpa using congrArg (fun c : ℂ => c • V.Ω) hz
  rwa [← h0]

def D3.east (n : ℕ) : Spacetime := (n : ℝ) • coord 1

/-- A bounded even local operator commutes eventually with each fixed
local probe. The fixed shift is allowed before sending n to infinity. -/
def D3.CyclicFar (V : Vacuum H) (A : H →L[ℂ] H) : Prop :=
  Dense {v : H | ∃ B : H →L[ℂ] H, v = B V.Ω ∧ ∃ R : ℝ,
    ∀ x : Spacetime, R + |x 0| ≤ x 1 → Commute (V.translate A x) B}

theorem D3.Vacuum.shift_far (V : Vacuum H) (A B : H →L[ℂ] H) {R : ℝ}
    (far : ∀ x : Spacetime, R + |x 0| ≤ x 1 → Commute (V.translate A x) B)
    (x : Spacetime) : ∀ᶠ n : ℕ in atTop,
      V.translate A (east n + x) (B V.Ω) = B (V.U (east n) (V.U x (A V.Ω))) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (R + |x 0| - x 1))] with n hn
  have he : R + |(east n + x) 0| ≤ (east n + x) 1 := by
    norm_num [east, coord]
    linarith
  rw [← ContinuousLinearMap.mul_apply, (far _ he).eq, ContinuousLinearMap.mul_apply,
    translate, ContinuousLinearMap.mul_apply, V.fixed, V.add]
  rfl

private theorem convex_eventually {ι : Type*} {l : Filter ι}
    {f : ι → H →L[ℂ] ℂ} (a : ℂ) (K : ℝ) :
    Convex ℝ {w : H | ∀ᶠ i in l, ‖a - f i w‖ ≤ K} := by
  intro x hx y hy t s ht hs he
  filter_upwards [hx,hy] with i h1 h2
  have h := (convex_closedBall a K : Convex ℝ (Metric.closedBall a K))
  have h' := h (show f i x ∈ Metric.closedBall a K by
    rwa [Metric.mem_closedBall, dist_comm, dist_eq_norm])
    (show f i y ∈ Metric.closedBall a K by
      rwa [Metric.mem_closedBall, dist_comm, dist_eq_norm]) ht hs he
  rw [Metric.mem_closedBall, dist_comm, dist_eq_norm] at h'
  rw [map_add, ← Complex.coe_smul t, ← Complex.coe_smul s, map_smul, map_smul,
    Complex.coe_smul, Complex.coe_smul]
  exact h'

theorem D3.Vacuum.bound_far [CompleteSpace H] (V : Vacuum H) {A : H →L[ℂ] H}
    (vac : ⟪V.Ω,A V.Ω⟫_ℂ = 0) (cyc : CyclicFar V A)
    (u v : H) {K : ℝ} (h : ∀ x, ‖⟪u,A v⟫_ℂ - ⟪u,V.translate A x v⟫_ℂ‖ ≤ K) :
    ‖⟪u,A v⟫_ℂ‖ ≤ K := by
  let a := ⟪u,A v⟫_ℂ
  have bound : ∀ z : H, ‖a‖ ≤ K + ‖u‖ * (‖A‖ * ‖v-z‖) := by
    intro z
    refine closure_minimal (t := {w : H | ‖a‖ ≤ K + ‖u‖ * (‖A‖ * ‖v-w‖)})
      ?_ (isClosed_le continuous_const (by fun_prop)) (cyc z)
    rintro _ ⟨B,rfl,R,far⟩
    let δ := K + ‖u‖ * (‖A‖ * ‖v-B V.Ω‖)
    let L (n : ℕ) := (innerSL ℂ u).comp (B.comp (V.U (east n)))
    let Z := {w : H | ∀ᶠ n in atTop, ‖a - L n w‖ ≤ δ}
    have sub : range (fun x => V.U x (A V.Ω)) ⊆ Z := by
      rintro _ ⟨x,rfl⟩
      filter_upwards [V.shift_far A B far x] with n hn
      let T := V.translate A (east n+x)
      have ht : ‖T‖ ≤ ‖A‖ := block_norm _ _ _ (V.contract _) (V.contract _)
      change ‖a - ⟪u,B (V.U (east n) (V.U x (A V.Ω)))⟫_ℂ‖ ≤ δ
      rw [← hn]
      refine (norm_sub_le_norm_sub_add_norm_sub _ ⟪u,T v⟫_ℂ _).trans (add_le_add (h _) ?_)
      rw [← inner_sub_right, ← map_sub]
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (T.le_of_opNorm_le ht _) (norm_nonneg _))
    have hz : (0 : H) ∈ closure Z :=
      closure_mono (convexHull_min sub (convex_eventually (f := L) a δ)) (V.orbit_zero vac)
    have hb : (0 : H) ∈ {w : H | ‖a‖ ≤ δ + ‖u‖ * (‖B‖ * ‖w‖)} := by
      refine closure_minimal ?_ (isClosed_le continuous_const (by fun_prop)) hz
      intro w hw
      obtain ⟨n,hn⟩ := Filter.Eventually.exists hw
      change ‖a‖ ≤ δ + ‖u‖ * (‖B‖ * ‖w‖)
      have hl : ‖V.U (east n) w‖ ≤ ‖w‖ := by
        simpa using (V.U (east n)).le_of_opNorm_le (V.contract _) w
      have e : ‖L n w‖ ≤ ‖u‖ * (‖B‖ * ‖w‖) :=
        (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
          ((B.le_opNorm _).trans (mul_le_mul_of_nonneg_left hl (norm_nonneg _))) (norm_nonneg _))
      linarith [norm_sub_norm_le a (L n w)]
    change ‖a‖ ≤ δ
    simpa using hb
  simpa [a] using bound v

theorem D3.matrix_norm (B : H →L[ℂ] H) {K : ℝ} (hk : 0 ≤ K)
    (h : ∀ x y, ‖⟪x,B y⟫_ℂ‖ ≤ K * (‖x‖ * ‖y‖)) : ‖B‖ ≤ K := by
  apply B.opNorm_le_bound hk
  intro y
  by_cases hz : B y = 0
  · rw [hz,norm_zero]
    positivity
  have e := (Complex.re_le_norm _).trans (h (B y) y)
  rw [self_re, sq, mul_left_comm K] at e
  exact le_of_mul_le_mul_left e (norm_pos_iff.mpr hz)

/-! ## Continuum interface

In this section all energies are in units of the cone radius. The
representation and the spectral family are linked on the same H and D.
The generator identity on vector orbits gives a weak derivative for
any bounded operator. The operator need not preserve D.
-/

def D3.matrix (V : Vacuum H) (B : H →L[ℂ] H) (u v : D) (x : Spacetime) : ℂ :=
  ⟪(u : H), V.translate B x v⟫_ℂ

def D3.vector (V : Vacuum H) (u : D) (x : Spacetime) := V.U (-x) u

structure D3.Units (V : Vacuum H) (S : Superalgebra D) (P : ℝ → H →L[ℂ] H)
    (Γ : Module.End ℂ D) : Prop where
  cut : EnergyCut (S.P 0) P
  parity : Parity (weight S) Γ
  odd : ∀ z w, Γ * realCharge S z w = -(realCharge S z w * Γ)
  generator : ∀ (u : D) t, HasLineDerivAt ℝ (D3.vector V u)
    ((-Complex.I) • (momentum S t u : H)) 0 t

variable {S : Superalgebra D} {V : Vacuum H}

theorem D3.matrix_vector (V : Vacuum H) (B : H →L[ℂ] H) (u v : D) (x : Spacetime) :
    D3.matrix V B u v x = ⟪D3.vector V u x,B (D3.vector V v x)⟫_ℂ := by
  rw [D3.matrix,Vacuum.translate,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    D3.vector,D3.vector,V.adj,neg_neg]

theorem D3.Units.vector_derivative (m : Units V S P Γ) (u : D) (x t : Spacetime) :
    HasLineDerivAt ℝ (D3.vector V u) ((-Complex.I) • D3.vector V (momentum S t u) x) x t := by
  have h := m.generator u t
  unfold HasLineDerivAt at h ⊢
  have a := ((V.U (-x)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h
  change HasDerivAt (fun s : ℝ => V.U (-x) (D3.vector V u (0 + s • t)))
    (V.U (-x) ((-Complex.I) • (momentum S t u : H))) 0 at a
  simp only [zero_add, map_smul] at a
  have eq : (fun s : ℝ => D3.vector V u (x+s • t)) =
      fun s : ℝ => V.U (-x) (D3.vector V u (s • t)) := by
    funext s
    rw [D3.vector,D3.vector,neg_add_rev,add_comm (- (s • t)), V.add]
    rfl
  rw [eq]
  exact a

/-- Continuous directional derivatives with a continuous linear dependence on
the direction give a Fréchet derivative. We apply the mean value bound on
a line segment to the first-order remainder. -/
private theorem from_lines (f : Spacetime → H) (L : Spacetime → Spacetime →L[ℝ] H)
    (hc : Continuous L) (hd : ∀ x v, HasLineDerivAt ℝ f (L x v) x v) :
    Differentiable ℝ f := by
  intro x
  apply HasFDerivAt.differentiableAt (f' := L x)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro c hpos
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := x)) c hpos
  filter_upwards [Metric.ball_mem_nhds (0 : Spacetime) hδ] with v hv
  rw [Metric.mem_ball,dist_zero_right] at hv
  let g (t : ℝ) := f (x + t • v) - t • L x v
  have hg (t : ℝ) : HasDerivAt g ((L (x + t • v) - L x) v) t := by
    have hh : HasDerivAt (fun s : ℝ => f (x + t • v + s • v)) (L (x + t • v) v) (t-t) := by
      rw [sub_self]
      exact hd _ _
    have hy := HasDerivAt.comp_sub_const t t hh
    have eq (s : ℝ) : x + t • v + (s - t) • v = x + s • v := by
      rw [sub_smul]
      abel
    simp only [eq] at hy
    simpa only [g,ContinuousLinearMap.sub_apply,one_smul] using
      hy.sub ((hasDerivAt_id' t).smul_const (L x v))
  have hh : ‖g 1 - g 0‖ ≤ c * ‖v‖ := by
    refine norm_image_sub_le_of_norm_deriv_le_segment_01'
      (fun t _ => (hg t).hasDerivWithinAt) (fun t ht => ?_)
    have b : dist (x + t • v) x < δ := by
      rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2.le).trans_lt hv
    have q := h b
    rw [dist_eq_norm] at q
    exact ContinuousLinearMap.le_of_opNorm_le _ q.le _
  simpa only [g,zero_smul,one_smul,add_zero,sub_zero,sub_right_comm] using hh

/-- In four dimensions strong continuity suffices to make the derivative
continuous in operator norm. Each coefficient is a single vector orbit. -/
theorem D3.Units.vectors (m : Units V S P Γ) (u : D) :
    Differentiable ℝ (D3.vector V u) := by
  let A (i : Fin 4) : H →L[ℝ] Spacetime →L[ℝ] H :=
    ContinuousLinearMap.smulRightL ℝ Spacetime H (ContinuousLinearMap.proj i)
  let L (x : Spacetime) := ∑ i : Fin 4, A i ((-Complex.I) • D3.vector V (S.P i u) x)
  have cont : Continuous L := by
    refine continuous_finset_sum _ fun i _ => (A i).continuous.comp ?_
    exact continuous_const.smul ((V.strong (S.P i u : H)).comp continuous_neg)
  apply from_lines _ L cont
  intro x v
  have eq : L x v = (-Complex.I) • D3.vector V (momentum S v u) x := by
    unfold L
    rw [ContinuousLinearMap.sum_apply]
    change ∑ i : Fin 4, v i • ((-Complex.I) • D3.vector V (S.P i u) x) = _
    simp only [D3.vector,momentum,LinearMap.sum_apply,LinearMap.smul_apply,
      Submodule.coe_sum,Submodule.coe_smul,map_sum,map_smul,Finset.smul_sum,← Complex.coe_smul]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
  rw [eq]
  exact m.vector_derivative _ _ _

theorem D3.Units.diff (m : Units V S P Γ) (B : H →L[ℂ] H) (u v : D) :
    Differentiable ℝ (D3.matrix V B u v) := by
  rw [funext (matrix_vector V B u v)]
  exact (m.vectors u).inner ℂ ((B.restrictScalars ℝ).differentiable.comp (m.vectors v))

/-- Translation differentiation acts on two smooth vectors, so the
intervening observable can be any bounded operator. -/
theorem D3.Units.ward (m : Units V S P Γ) (B : H →L[ℂ] H) (u v : D) (x t : Spacetime) :
    HasLineDerivAt ℝ (D3.matrix V B u v)
      (Complex.I * (D3.matrix V B (momentum S t u) v x - D3.matrix V B u (momentum S t v) x)) x t := by
  have hu := m.vector_derivative u x t
  have hv := m.vector_derivative v x t
  unfold HasLineDerivAt at hu hv ⊢
  have hb := (B.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hv
  change HasDerivAt (fun s : ℝ => B (D3.vector V v (x + s • t)))
    (B ((-Complex.I) • D3.vector V (momentum S t v) x)) 0 at hb
  have h := hu.inner ℂ hb
  rw [map_smul,inner_smul_left,inner_smul_right,map_neg,Complex.conj_I,neg_neg] at h
  simp only [zero_smul, add_zero] at h
  simp only [matrix_vector]
  convert h using 1
  ring

theorem D3.momentum_sym (S : Superalgebra D) (hs : ∀ i, D3.Sym (S.P i)) (t : Spacetime) :
    D3.Sym (momentum S t) := by
  intro u v
  simp only [momentum, LinearMap.sum_apply, LinearMap.smul_apply, sum_inner, inner_sum,
    inner_smul_left, inner_smul_right, Complex.conj_ofReal, hs _ _ _]

theorem D3.momentum_coord (S : Superalgebra D) (i : Fin 4) : momentum S (coord i) = S.P i := by
  unfold momentum
  rw [Finset.sum_eq_single i]
  · simp [coord]
  · intro j _ h
    simp [coord, Ne.symm h]
  · simp

/-- The high-energy estimate implies strong convergence on the core.
Only integer thresholds are needed for this limit. -/
theorem D3.cut_limit (S : Superalgebra D) {P : ℝ → H →L[ℂ] H}
    (p : EnergyCut (S.P 0) P) (v : D) :
    Tendsto (fun n : ℕ => P n v) atTop (𝓝 (v : H)) := by
  have h : Tendsto (fun n : ℕ => P n v - (v : H)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat (2 * ‖S.P 0 v‖))
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hp : 0 < (n : ℝ) := by exact_mod_cast hn
    have t := (p.high n hp.le v).trans (norm_sub_le _ _)
    have k := p.core_contract hp.le (S.P 0 v : H)
    change ‖P n (S.P 0 v : H)‖ ≤ ‖S.P 0 v‖ at k
    rw [norm_sub_rev,le_div_iff₀ hp,mul_comm, two_mul]
    exact t.trans (add_le_add le_rfl k)
  simpa using h.add (tendsto_const_nhds (x := (v : H)))

theorem D3.cut_total (S : Superalgebra D) {P : ℝ → H →L[ℂ] H}
    (p : EnergyCut (S.P 0) P) (v : H) (h : ∀ E, 0 ≤ E → P E v = 0) : v = 0 := by
  apply S.dense.eq_zero_of_inner_left
  intro u
  have t := (tendsto_const_nhds (x := v)).inner (𝕜 := ℂ) (cut_limit S p u)
  apply tendsto_nhds_unique t
  have eq : (fun n : ℕ => ⟪v,P n u⟫_ℂ) = fun _ => (0 : ℂ) := by
    funext n
    rw [← p.hermitian n (by positivity),h n (by positivity),inner_zero_left]
  rw [eq]
  exact tendsto_const_nhds

/-- Differentiating the conjugation of a translation gives weak
commutation on the original domain, with no domain claim on U(x)v. -/
theorem D3.Units.move (m : Units V S P Γ) (x : Spacetime) (i : Fin 4) (u v : D) :
    ⟪(S.P i u : H),V.U x v⟫_ℂ = ⟪(u : H),V.U x (S.P i v)⟫_ℂ := by
  have eq (y : Spacetime) : V.translate (V.U x) y = V.U x := by
    rw [Vacuum.translate,← V.add,← V.add,add_comm y x,add_neg_cancel_right]
  have h := m.ward (V.U x) u v 0 (coord i)
  unfold HasLineDerivAt at h
  simp only [momentum_coord,D3.matrix,eq] at h
  have a := h.unique (hasDerivAt_const _ _)
  exact sub_eq_zero.mp ((mul_eq_zero.mp a).resolve_left Complex.I_ne_zero)

theorem D3.Units.symm (m : Units V S P Γ) (i : Fin 4) : D3.Sym (S.P i) := by
  intro u v
  have h := m.move 0 i u v
  rw [V.zero,ContinuousLinearMap.one_apply,ContinuousLinearMap.one_apply] at h
  exact h

private theorem band_shift (m : Units V S P Γ) (x : Spacetime)
    (he : 0 ≤ e) (v : D) (hv : P e v = (v : H)) {L : ℝ} (hL : 0 ≤ L) :
    P e (P L (V.U x v)) = P L (V.U x v) := by
  let B := (m.cut.core hL).comp ((V.U x).toLinearMap.comp D.subtype)
  have comm : Commute (S.P 0) B := by
    apply LinearMap.ext
    intro w
    apply ext_inner_left ℂ
    intro u
    change ⟪u,S.P 0 (B w)⟫_ℂ = ⟪u,B (S.P 0 w)⟫_ℂ
    rw [← m.symm 0]
    change ⟪(S.P 0 u : H),P L (V.U x w)⟫_ℂ = ⟪(u : H),P L (V.U x (S.P 0 w))⟫_ℂ
    rw [← m.cut.hermitian L hL, ← m.cut.hermitian L hL, m.cut.reduce L hL]
    exact m.move x 0 (m.cut.core hL u) w
  apply m.cut.preserve he B comm (show (0:ℝ) ≤ 1 from zero_le_one) _ hv
  intro u _
  exact (m.cut.core_contract hL _).trans ((V.U x).le_of_opNorm_le (V.contract x) _)

theorem D3.Units.band (m : Units V S P Γ) (x : Spacetime)
    (he : 0 ≤ e) (v : D) (hv : P e v = (v : H)) :
    P e (V.U x v) = V.U x v := by
  apply S.dense.eq_of_inner_left
  intro u
  rw [m.cut.hermitian e he]
  have a := (tendsto_const_nhds (x := V.U x v)).inner (𝕜 := ℂ) (cut_limit S m.cut (m.cut.core he u))
  have b := (tendsto_const_nhds (x := V.U x v)).inner (𝕜 := ℂ) (cut_limit S m.cut u)
  refine tendsto_nhds_unique_of_eventuallyEq a b ?_
  filter_upwards with n
  change ⟪V.U x v,P n (P e u)⟫_ℂ = ⟪V.U x v,P n u⟫_ℂ
  rw [← m.cut.hermitian n (by positivity),← m.cut.hermitian n (by positivity),
    ← m.cut.hermitian e he,band_shift m x he v hv (by positivity)]

/-- The forward-cone inequalities used below follow from the six
coordinate null directions in the supersymmetry algebra. -/
theorem D3.coordinate_cone (S : Superalgebra D) (i : Fin 4) (x : D) :
    -(⟪x,S.P 0 x⟫_ℂ).re ≤ (⟪x,S.P i x⟫_ℂ).re ∧
    (⟪x,S.P i x⟫_ℂ).re ≤ (⟪x,S.P 0 x⟫_ℂ).re := by
  have p (z w : ℂ) : 0 ≤ (⟪x,(realCharge S z w * realCharge S z w) x⟫_ℂ).re := by
    rw [Module.End.mul_apply,← charge_sym,self_re]
    positivity
  simp only [charge_square,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    inner_add_right,inner_sub_right,inner_smul_right] at p
  have a := p 1 0
  have b := p 0 1
  have c := p 1 1
  have d := p 1 (-1)
  have f := p 1 Complex.I
  have g := p 1 (-Complex.I)
  norm_num [Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.mul_im,Complex.add_im,
    Complex.sub_im,Complex.conj_I] at a b c d f g
  fin_cases i
  · exact ⟨neg_le_self (S.positive x),le_rfl⟩
  · change -(⟪(x : H),(S.P 0 x : H)⟫_ℂ).re ≤ (⟪(x : H),(S.P 1 x : H)⟫_ℂ).re ∧
      (⟪(x : H),(S.P 1 x : H)⟫_ℂ).re ≤ (⟪(x : H),(S.P 0 x : H)⟫_ℂ).re
    constructor <;> linarith only [c,d]
  · change -(⟪(x : H),(S.P 0 x : H)⟫_ℂ).re ≤ (⟪(x : H),(S.P 2 x : H)⟫_ℂ).re ∧
      (⟪(x : H),(S.P 2 x : H)⟫_ℂ).re ≤ (⟪(x : H),(S.P 0 x : H)⟫_ℂ).re
    constructor <;> linarith only [f,g]
  · change -(⟪(x : H),(S.P 0 x : H)⟫_ℂ).re ≤ (⟪(x : H),(S.P 3 x : H)⟫_ℂ).re ∧
      (⟪(x : H),(S.P 3 x : H)⟫_ℂ).re ≤ (⟪(x : H),(S.P 0 x : H)⟫_ℂ).re
    constructor <;> linarith only [a,b]

theorem D3.Units.fixed_momentum (m : Units V S P Γ) {E : ℝ} (he : 0 ≤ E)
    (i : Fin 4) (v : D) (hv : P E v = (v : H)) : P E (S.P i v) = (S.P i v : H) := by
  have h := m.generator v (coord i)
  rw [momentum_coord] at h
  unfold HasLineDerivAt at h
  have hf := ((P E).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h
  change HasDerivAt (fun s : ℝ => P E (D3.vector V v (0 + s • coord i)))
    (P E ((-Complex.I) • (S.P i v : H))) 0 at hf
  have eq (x) : P E (D3.vector V v x) = D3.vector V v x := m.band (-x) he _ hv
  simp only [eq,map_smul] at hf
  exact smul_right_injective _ (neg_ne_zero.mpr Complex.I_ne_zero) (hf.unique h)

private theorem momentum_cross (m : Units V S P Γ) {E : ℝ} (he : 0 ≤ E)
    (i : Fin 4) (u v : D) (hu : P E u = (u : H)) (hv : P E v = (v : H)) :
    4 * (⟪u,S.P i v⟫_ℂ).re ≤ 2 * E * (‖u‖^2 + ‖v‖^2) := by
  have b (x : D) (hx : P E x = (x : H)) :
      -(E * ‖x‖^2) ≤ (⟪x,S.P i x⟫_ℂ).re ∧ (⟪x,S.P i x⟫_ℂ).re ≤ E * ‖x‖^2 := by
    have h := (Complex.re_le_norm ⟪x,S.P 0 x⟫_ℂ).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (m.cut.low E he x hx) (norm_nonneg _)))
    rw [mul_left_comm,← sq] at h
    exact ⟨(neg_le_neg h).trans (coordinate_cone S i x).1,(coordinate_cone S i x).2.trans h⟩
  have h := add_le_add (b (u+v) (by simp only [Submodule.coe_add,map_add,hu,hv])).2
    (neg_le_neg (b (u-v) (by simp only [Submodule.coe_sub,map_sub,hu,hv])).1)
  have eq : (⟪v,S.P i u⟫_ℂ).re = (⟪u,S.P i v⟫_ℂ).re := by
    rw [← m.symm i,← inner_conj_symm,Complex.conj_re]
  simp only [map_add,map_sub,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,
    Complex.add_re,Complex.sub_re,eq] at h
  linarith only [h,congrArg (fun t => E*t) (parallelogram_law_with_norm ℂ u v)]

theorem D3.Units.spectral (m : Units V S P Γ) (E : ℝ) (he : 0 ≤ E) (i : Fin 4) (v : D)
    (hv : P E v = (v : H)) : P E (S.P i v) = (S.P i v : H) ∧ ‖S.P i v‖ ≤ E * ‖v‖ := by
  have fixed := m.fixed_momentum he i v hv
  refine ⟨fixed,?_⟩
  have h (t : ℝ) (ht : 0 ≤ t) :
      4 * (t * ‖S.P i v‖^2) ≤ 2 * E * (‖S.P i v‖^2 + (t * ‖v‖)^2) := by
    have a := momentum_cross m he i (S.P i v) ((t : ℂ) • v) fixed
      (by simp only [Submodule.coe_smul,map_smul,hv])
    simpa only [map_smul,inner_smul_right,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero,self_re,norm_smul,Complex.norm_real,
      Real.norm_of_nonneg ht] using a
  apply le_of_sq_le_sq _ (by positivity)
  rcases he.eq_or_lt with h0|hp
  · subst E
    linarith only [h 1 zero_le_one]
  · apply le_of_mul_le_mul_left _ hp
    linarith only [h E he]

theorem D3.Units.reduces (m : Units V S P Γ) (E : ℝ) (he : 0 ≤ E) (x : Spacetime) :
    Commute (P E) (V.U x) := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  simp only [ContinuousLinearMap.mul_apply]
  have a (x : Spacetime) (w : H) : P E (V.U x (P E w)) = V.U x (P E w) :=
    m.band x he (m.cut.core he w) (m.cut.core_fixed he w)
  rw [← m.cut.hermitian E he,← a x v,← m.cut.hermitian E he,← neg_neg x,← V.adj,← V.adj,
    ← m.cut.hermitian E he,a (-x) u]

/-- The vacuum used to test a physical smear in D.3 is on the very
same domain. This follows from totality and the invariant line. -/
theorem D3.Units.vacuum_mem (m : Units V S P Γ) : V.Ω ∈ D := by
  by_contra h
  have hz : V.Ω = 0 := by
    apply cut_total S m.cut
    intro E he
    have fixed (x : Spacetime) : V.U x (P E V.Ω) = P E V.Ω := by
      rw [← ContinuousLinearMap.mul_apply,← (m.reduces E he x).eq,
        ContinuousLinearMap.mul_apply,V.fixed]
    obtain ⟨z,eq⟩ := V.unique _ fixed
    by_cases h0 : z = 0
    · rw [eq,h0,zero_smul]
    have mem := D.smul_mem z⁻¹ (m.cut.domain E he V.Ω)
    rw [eq,inv_smul_smul₀ h0] at mem
    exact False.elim (h mem)
  have hn := V.unit
  rw [hz,norm_zero] at hn
  exact zero_ne_one hn

def D3.Units.vacuum (m : Units V S P Γ) : D := ⟨V.Ω,m.vacuum_mem⟩

theorem D3.Units.vacuum_momentum (m : Units V S P Γ) (i : Fin 4) :
    S.P i m.vacuum = 0 := by
  have h := m.generator m.vacuum (coord i)
  rw [momentum_coord] at h
  unfold HasLineDerivAt at h
  have eq : D3.vector V m.vacuum = fun _ => V.Ω := funext fun x => V.fixed (-x)
  rw [eq] at h
  have a := h.unique (hasDerivAt_const _ _)
  exact Subtype.ext ((smul_eq_zero.mp a).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero))

theorem D3.Units.vacuum_cut (m : Units V S P Γ) {E : ℝ} (he : 0 ≤ E) : P E V.Ω = V.Ω := by
  apply m.cut.right E he
  intro L hl
  have hL := he.trans_lt hl
  have h := m.cut.high L hL.le m.vacuum
  rw [m.vacuum_momentum,Submodule.coe_zero,map_zero,sub_zero,norm_zero] at h
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp
    (le_of_mul_le_mul_left (by simpa only [mul_zero] using h) hL))).symm

theorem D3.Units.vacuum_charges (m : Units V S P Γ) (i : Fin 2) :
    S.Q i m.vacuum = 0 ∧ S.bar i m.vacuum = 0 := by
  have h := S.charge_bound m.vacuum i (le_refl (0 : ℝ))
    (by rw [m.vacuum_momentum,norm_zero,zero_mul])
  simpa using h

theorem D3.Units.scale [CompleteSpace H] (m : Units V S P Γ) : Scale (weight S) where
  dense := S.dense
  total := weight_dense S m.cut (m.symm 0) (cut_total S m.cut)
  expand := weight_expand S
  symm := weight_sym S (m.symm 0)

theorem D3.Units.local_derivative (m : Units V S P Γ) {B : H →L[ℂ] H}
    {A : Spacetime → Module.End ℂ D} (read : ∀ x (v : D), V.translate B x v = (A x v : H))
    (u v : D) (x t : Spacetime) :
    HasLineDerivAt ℝ (fun z => ⟪u,A z v⟫_ℂ)
      (Complex.I * ⟪u,bracket (momentum S t) (A x) v⟫_ℂ) x t := by
  have h := m.ward B u v x t
  have eq (w z : D) (y : Spacetime) : D3.matrix V B w z y = ⟪w,A y z⟫_ℂ := by
    rw [D3.matrix,read]; rfl
  simp only [funext (eq u v), eq, momentum_sym S m.symm t u] at h
  simpa only [bracket, LinearMap.sub_apply, Module.End.mul_apply, inner_sub_right] using h

theorem D3.Vacuum.translation_sub (V : Vacuum H) (B : H →L[ℂ] H)
    (x : Spacetime) (v : H) :
    V.translate (V.center B) x v = V.translate B x v - V.expect B • v := by
  have he : V.U x * V.U (-x) = 1 := by rw [← V.add, add_neg_cancel, V.zero]
  simp only [translate, center, ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, map_sub, map_smul]
  rw [← ContinuousLinearMap.mul_apply (V.U x) (V.U (-x)), he, ContinuousLinearMap.one_apply]

def D3.compression (P : ℝ → H →L[ℂ] H) (e : ℝ) (B : H →L[ℂ] H) := P e * B * P e

theorem D3.Units.block (m : Units V S P Γ) (he : 0 ≤ e)
    (B : H →L[ℂ] H) (u v : D) (hu : P e u = (u : H)) (hv : P e v = (v : H))
    (x : Spacetime) : ‖D3.matrix V B u v x‖ ≤ ‖compression P e B‖ * (‖u‖ * ‖v‖) := by
  have h : V.translate (compression P e B) x = compression P e (V.translate B x) := by
    simp only [Vacuum.translate, compression, mul_assoc]
    rw [← mul_assoc (V.U x) (P e), ← (m.reduces e he x).eq, mul_assoc,
      (m.reduces e he (-x)).eq]
  have t := block_norm _ (compression P e B) _ (V.contract x) (V.contract (-x))
  change ‖V.translate (compression P e B) x‖ ≤ _ at t
  rw [h] at t
  have hc := (norm_inner_le_norm (𝕜 := ℂ) (u : H) (compression P e (V.translate B x) v)).trans
    (mul_le_mul_of_nonneg_left ((compression P e (V.translate B x)).le_of_opNorm_le t (v : H))
      (norm_nonneg _))
  rw [compression, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, hv,
    ← m.cut.hermitian e he, hu, mul_left_comm] at hc
  exact hc

theorem D3.difference_of_derivative (f : Spacetime → ℂ) (df : Differentiable ℝ f)
    {K : ℝ} (bound : ∀ x, ‖fderiv ℝ f x‖ ≤ K) : Difference f K := by
  intro x y
  exact (convex_univ : Convex ℝ (univ : Set Spacetime)).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) (f := f) (fun t _ => df t) (fun t _ => bound t) (mem_univ y) (mem_univ x)

theorem D3.Units.difference (m : Units V S P Γ) (he : 0 ≤ e)
    (B : H →L[ℂ] H) (u v : H) :
    Difference (D3.matrix V B (m.cut.core he u) (m.cut.core he v))
      (8*e*‖compression P e B‖*(‖u‖*‖v‖)) := by
  let x := m.cut.core he u
  let y := m.cut.core he v
  have hx : P e x = (x : H) := m.cut.core_fixed he u
  have hy : P e y = (y : H) := m.cut.core_fixed he v
  have bx : ‖x‖ ≤ ‖u‖ := m.cut.core_contract he u
  have by' : ‖y‖ ≤ ‖v‖ := m.cut.core_contract he v
  apply difference_of_derivative _ (m.diff B x y)
  intro t
  rw [show 8*e*‖compression P e B‖*(‖u‖*‖v‖) =
      4*(2*e*‖compression P e B‖*(‖u‖*‖v‖)) by ring]
  refine four_partials _ (by positivity) ?_
  intro i
  have a := m.spectral e he i x hx
  have b := m.spectral e he i y hy
  have h := ((m.diff B x y t).hasFDerivAt.hasLineDerivAt (coord i)).unique
    (m.ward B x y t (coord i))
  rw [momentum_coord] at h
  unfold coord at h
  rw [h, norm_mul, Complex.norm_I, one_mul]
  refine (norm_sub_le _ _).trans ((add_le_add (m.block he B _ _ a.1 hy t)
    (m.block he B _ _ hx b.1 t)).trans ?_)
  have eq : 2*e*‖compression P e B‖*(‖u‖*‖v‖) =
      ‖compression P e B‖*(e*‖u‖*‖v‖) + ‖compression P e B‖*(‖u‖*(e*‖v‖)) := by ring
  rw [eq]
  exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul
    (a.2.trans (mul_le_mul_of_nonneg_left bx he)) by' (norm_nonneg _) (by positivity))
    (norm_nonneg _)) (mul_le_mul_of_nonneg_left (mul_le_mul bx
      (b.2.trans (mul_le_mul_of_nonneg_left by' he)) (norm_nonneg _) (norm_nonneg _))
      (norm_nonneg _))

/-! ## A local Hermitian observable after time smoothing -/

/-- These locality conditions involve bounded observables, generating
fields, and variations of generating fields only. In particular they
contain no locality premise on the charge variation of the observable. -/
structure D3.Local [CompleteSpace H] (V : Vacuum H) (S : Superalgebra D)
    (Γ : Module.End ℂ D) (B : H →L[ℂ] H)
    (A : Spacetime → Module.End ℂ D) (d : ℝ) : Prop where
  read : ∀ x (u : D), V.translate B x u = (A x u : H)
  even : ∀ x, Commute Γ (A x)
  cyclic : CyclicFar V B
  nearby : ∀ x y, Apart d x y → ∀ t : Spacetime,
    ∀ᶠ s : ℝ in 𝓝 0, Commute (A y) (A (x + s • t))
  generators : ∀ x y, Apart d x y → ∃ fields : Set (Module.End ℂ D),
    Generated fields (V.translate B y) ∧ (∀ F ∈ fields, FieldsBounded (weight S) F) ∧
    ∀ F ∈ fields, ∀ z w, Remote Γ (realCharge S z w) (A x) F

variable {d : ℝ} {c : ℕ → ℝ}

structure D3.Smoothed [CompleteSpace H] (V : Vacuum H) (S : Superalgebra D)
    (Γ : Module.End ℂ D) (B : H →L[ℂ] H)
    (A : Spacetime → Module.End ℂ D) (d : ℝ) (c : ℕ → ℝ) : Prop
    extends Local V S Γ B A d where
  symm : ∀ x, D3.Sym (A x)
  smooth : ∀ x, SmoothCost (weight S) (A x) c

variable {B₀ : H →L[ℂ] H} {A₀ : Spacetime → Module.End ℂ D}

theorem D3.Smoothed.anticommute [CompleteSpace H] (m : Units V S P Γ)
    (l : Smoothed V S Γ B₀ A₀ d c) (hc : ∀ j, 0 ≤ c j)
    {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    {t : Spacetime} (sq : realCharge S z w * realCharge S z w = momentum S t)
    {x y : Spacetime} (far : Apart d x y) :
    bracket (realCharge S z w) (A₀ x) * bracket (realCharge S z w) (A₀ y) +
    bracket (realCharge S z w) (A₀ y) * bracket (realCharge S z w) (A₀ x) = 0 := by
  obtain ⟨fields,gen,bounds,remote⟩ := l.generators x y far
  apply second_locality (first_locality m.scale m.parity (charge_time S z w)
    (charge_scale S hz hw) (charge_sym S z w) (l.symm x) (m.odd z w)
    (l.even x) (l.even y) hc (l.smooth x) (l.read y) gen bounds
    (fun F hf => remote F hf z w))
  rw [sq]
  exact derivative_local A₀ (l.symm y) (l.nearby x y far t)
    fun u v => m.local_derivative l.read u v x t

theorem D3.cost_nonneg (hc : ∀ j, 0 ≤ c j) : 0 ≤ cost c := by
  unfold cost
  have := hc 0
  have := hc 1
  positivity

theorem D3.Smoothed.first_sum [CompleteSpace H] (m : Units V S P Γ)
    (l : Smoothed V S Γ B₀ A₀ d c) (hc : ∀ j, 0 ≤ c j)
    (hd : 0 < d) (he : 0 ≤ e) (hle : e ≤ 1)
    {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    {t : Spacetime} (sq : realCharge S z w * realCharge S z w = momentum S t)
    (n : ℕ) (x : Spacetime) (v : H) :
    ‖∑ i : Cube n, bracket (realCharge S z w) (A₀ (x + offset d i)) (m.cut.core he v)‖ ≤
      8^n * (cost c * (2 * ‖v‖)) := by
  have hnc := cost_nonneg hc
  let y := m.cut.core he v
  have hy : ‖weight S y‖ ≤ 2 * ‖v‖ := by
    rw [weight, LinearMap.add_apply, Module.End.one_apply]
    have hq := m.cut.low e he y (m.cut.core_fixed he v)
    refine (norm_add_le _ _).trans ?_
    linarith [show ‖y‖ ≤ ‖v‖ from m.cut.core_contract he v,
      mul_le_of_le_one_left (norm_nonneg y) hle]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, ← pow_mul, mul_comm n, pow_mul, show (8:ℝ)^2 = 64 by norm_num, ← cube_card]
  exact odd_sum (fun i : Cube n => bracket (realCharge S z w) (A₀ (x + offset d i)))
    (fun i => skew_bracket (charge_sym S z w) (l.symm _))
    (fun _ _ h => l.anticommute m hc hz hw sq (offsets_apart hd.le h x)) y
    fun i => (variation_cost m.scale (charge_scale S hz hw) hc (l.smooth _) y).trans
      (mul_le_mul_of_nonneg_left hy hnc)

/-- The second charge acts on either external vector. -/
theorem D3.double_bracket (hq : D3.Sym Q) (ha : D3.Sym A) (u v : D) :
    ⟪u,bracket (Q*Q) A v⟫_ℂ =
      ⟪Q u,bracket Q A v⟫_ℂ - ⟪bracket Q A u,Q v⟫_ℂ := by
  rw [hq,skew_bracket hq ha,sub_neg_eq_add,← inner_add_right]
  simp only [bracket, LinearMap.sub_apply, Module.End.mul_apply, map_sub]
  congr 1
  abel

theorem D3.Smoothed.second_sum [CompleteSpace H] (m : Units V S P Γ)
    (l : Smoothed V S Γ B₀ A₀ d c) (hc : ∀ j, 0 ≤ c j)
    (hd : 0 < d) (he : 0 ≤ e) (hle : e ≤ 1)
    {t : Spacetime} (ray : NullRay S t)
    (n : ℕ) (x : Spacetime) (u v : H) :
    ‖∑ i : Cube n, ⟪m.cut.core he u,bracket (momentum S t)
      (A₀ (x + offset d i)) (m.cut.core he v)⟫_ℂ‖ ≤
      8^n * (32 * cost c * Real.sqrt e * (‖u‖ * ‖v‖)) := by
  obtain ⟨z,w,hz,hw,sq⟩ := ray
  have hnc := cost_nonneg hc
  simp_rw [← sq, double_bracket (charge_sym S z w) (l.symm _)]
  rw [Finset.sum_sub_distrib, ← inner_sum, ← sum_inner]
  have a := l.first_sum m hc hd he hle hz hw sq n x
  have b := charge_band S m.cut hz hw he
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_inner_le_norm _ _).trans
    (mul_le_mul (b u) (a v) (norm_nonneg _) (by positivity)))
    ((norm_inner_le_norm _ _).trans (mul_le_mul (a u) (b v) (norm_nonneg _)
      (by positivity)))).trans_eq ?_)
  ring

theorem D3.grid_derivative (d : ℝ) (f : Spacetime → ℂ) (df : Differentiable ℝ f)
    (n : ℕ) (x t : Spacetime) (g : Spacetime → ℂ)
    (hg : ∀ y, HasLineDerivAt ℝ f (Complex.I * g y) y t) :
    fderiv ℝ (grid d f n) x t = ((64:ℂ)^n)⁻¹ *
      (Complex.I * ∑ i : Cube n, g (x + offset d i)) := by
  have dg : Differentiable ℝ (grid d f n) := by
    unfold grid D3.mean
    fun_prop
  apply ((dg x).hasFDerivAt.hasLineDerivAt t).unique
  unfold HasLineDerivAt
  rw [Finset.mul_sum]
  refine HasDerivAt.const_mul _ (HasDerivAt.sum
    (A := fun i : Cube n => fun s : ℝ => f (x + s • t + offset d i)) ?_)
  intro i _
  simpa only [add_right_comm x _ (offset d i)] using
    (show HasDerivAt (fun s : ℝ => f (x + offset d i + s • t))
      (Complex.I * g (x + offset d i)) 0 from hg _)

theorem D3.Smoothed.grid_difference [CompleteSpace H] (m : Units V S P Γ)
    (l : Smoothed V S Γ B₀ A₀ d c) (hc : ∀ j, 0 ≤ c j)
    (hd : 0 < d) (he : 0 ≤ e) (hle : e ≤ 1)
    (u v : H) (n : ℕ) :
    Difference (grid d (D3.matrix V (V.center B₀) (m.cut.core he u) (m.cut.core he v)) n)
      (128 * cost c * Real.sqrt e * (‖u‖ * ‖v‖) / 8^n) := by
  let a := m.cut.core he u
  let b := m.cut.core he v
  let f := D3.matrix V (V.center B₀) a b
  have df : Differentiable ℝ f := m.diff _ _ _
  have dg : Differentiable ℝ (grid d f n) := by
    unfold grid D3.mean
    fun_prop
  have hnc := cost_nonneg hc
  apply difference_of_derivative _ dg
  intro x
  rw [show 128 * cost c * Real.sqrt e * (‖u‖ * ‖v‖) / 8^n =
    4 * (32 * cost c * Real.sqrt e * (‖u‖ * ‖v‖) / 8^n) by ring]
  apply frame_bound S _ (by positivity)
  intro t ht
  let g := fun y => ⟪a,bracket (momentum S t) (A₀ y) b⟫_ℂ
  have hg (y) : HasLineDerivAt ℝ f (Complex.I * g y) y t := by
    have eq : f = fun z => ⟪a,A₀ z b⟫_ℂ - V.expect B₀ * ⟪a,b⟫_ℂ := by
      funext z
      simp only [f,D3.matrix,V.translation_sub, l.read, inner_sub_right, inner_smul_right]
      rfl
    rw [eq]
    exact HasDerivAt.sub_const _ (m.local_derivative l.read a b y t)
  rw [grid_derivative d f df n x t g hg, norm_mul, norm_inv, norm_pow, norm_mul,
    Complex.norm_I, one_mul]
  have h64 : ‖(64:ℂ)‖ = 64 := by norm_num
  rw [h64, inv_mul_le_iff₀ (by positivity)]
  refine (l.second_sum m hc hd he hle ht n x u v).trans_eq ?_
  rw [show (64:ℝ)^n = 8^n * 8^n by rw [← mul_pow]; norm_num]
  field_simp
  ring

theorem D3.Vacuum.cyclic_center (V : Vacuum H) (h : CyclicFar V B₀) :
    CyclicFar V (V.center B₀) := by
  refine h.mono ?_
  rintro v ⟨B,hv,R,hB⟩
  refine ⟨B,hv,R,fun x hx => ?_⟩
  have he := (hB x hx).eq
  change V.translate (V.center B₀) x * B = B * V.translate (V.center B₀) x
  apply ContinuousLinearMap.ext
  intro u
  rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, V.translation_sub,
    V.translation_sub, map_sub, map_smul, ← ContinuousLinearMap.mul_apply, he]
  rfl

def D3.smoothConstant (d : ℝ) (c : ℕ → ℝ) := 2 * gridCost d (128 * cost c)

theorem D3.smooth_bound [CompleteSpace H] (m : Units V S P Γ)
    (l : Smoothed V S Γ B₀ A₀ d c) (hc : ∀ j, 0 ≤ c j)
    (hd : 0 < d) (he : 0 < e) (hle : e ≤ 1) :
    ‖compression P e (V.center B₀)‖ ≤ smoothConstant d c * e := by
  let A := V.center B₀
  let K := ‖compression P e A‖
  let L := gridCost d (128 * cost c)
  have hnc := cost_nonneg hc
  have hl : 0 ≤ L := by unfold L gridCost; positivity
  have hk : 0 ≤ K := norm_nonneg _
  suffices K ≤ K/2 + L*e by
    change K ≤ 2 * L * e
    linarith
  refine matrix_norm (compression P e A) (by positivity) ?_
  intro u v
  rw [compression, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply,
    ← m.cut.hermitian e he.le]
  refine V.bound_far (V.orthogonal B₀) (V.cyclic_center l.cyclic) _ _ ?_
  intro x
  have h := oscillation hd he (by positivity : 0 ≤ 128 * cost c) hk (by positivity)
    (m.difference he.le A u v) (l.grid_difference m hc hd he.le hle u v) 0 x
  have hzero : V.translate A 0 = A := by
    simp only [Vacuum.translate, neg_zero, V.zero, one_mul, mul_one]
  simp only [D3.matrix, hzero] at h
  exact h

/-! ## A fixed compact time average

Time smoothing is sufficient. Spatial translates will be tested on the
full smooth domain and then in finite spatial sums. -/
open scoped ContDiff ENat

def D3.bump : ContDiffBump (0 : ℝ) := ⟨1/32,1/16,by norm_num,by norm_num⟩

def D3.jet : ℕ → ℝ → ℝ
  | 0 => bump.normed volume
  | j+1 => fun x => fderiv ℝ (jet j) x 1

theorem D3.jet_smooth (j : ℕ) : ContDiff ℝ ∞ (jet j) := by
  induction j with
  | zero => exact bump.contDiff_normed
  | succ j ih =>
    rw [jet]
    exact (ih.fderiv_right (m := ∞)
      (by simp)).clm_apply contDiff_const

theorem D3.jet_support (j : ℕ) : HasCompactSupport (jet j) := by
  induction j with
  | zero => exact bump.hasCompactSupport_normed
  | succ j ih => exact (ih.fderiv ℝ).comp_left (g := fun l : ℝ →L[ℝ] ℝ => l 1) rfl

def D3.profile : Profiles ℝ 1 where
  f j t := (jet j t : ℂ)
  cont j := Complex.continuous_ofReal.comp (jet_smooth j).continuous
  supp j := (jet_support j).comp_left (g := Complex.ofReal) Complex.ofReal_zero
  diff j t := HasDerivAt.ofReal_comp
    (((jet_smooth j).differentiable (by simp) t).hasFDerivAt.hasLineDerivAt 1)

def D3.prices (j : ℕ) := ∫ t, ‖profile.f j t‖

theorem D3.prices_nonneg (j : ℕ) : 0 ≤ prices j := integral_nonneg fun _ => norm_nonneg _

theorem D3.profile_mass : ∫ t, profile.f 0 t = 1 := by
  change (∫ t, ((bump.normed volume t : ℝ) : ℂ)) = 1
  rw [integral_complex_ofReal, bump.integral_normed, Complex.ofReal_one]

theorem D3.prices_zero : prices 0 = 1 := by
  change (∫ t, ‖((bump.normed volume t : ℝ) : ℂ)‖) = 1
  simp_rw [Complex.norm_real, Real.norm_of_nonneg (bump.nonneg_normed _)]
  exact bump.integral_normed

def D3.timeVec (t : ℝ) := t • coord 0

theorem D3.Vacuum.cont (V : Vacuum H) (B : H →L[ℂ] H) (v : H) :
    Continuous (fun x => V.translate B x v) := by
  let f := fun x => B (V.U (-x) v)
  have hf : Continuous f := B.continuous.comp ((V.strong v).comp continuous_neg)
  apply continuous_iff_continuousAt.mpr
  intro x
  have h1 : Tendsto (fun y => V.U y (f y - f x)) (𝓝 x) (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    have h := (hf.tendsto x).sub_const (f x)
    rw [sub_self] at h
    exact squeeze_zero (fun _ => norm_nonneg _) (fun y => by
      simpa only [one_mul] using (V.U y).le_of_opNorm_le (V.contract y) (f y - f x))
      (by simpa only [norm_zero] using h.norm)
  have h := h1.add ((V.strong (f x)).tendsto x)
  simp only [map_sub, sub_add_cancel, zero_add] at h
  exact h

def D3.integrand (V : Vacuum H) (B : H →L[ℂ] H) (v : H) (t : ℝ) :=
  profile.f 0 t • V.translate B (timeVec t) v

theorem D3.integrand_int (V : Vacuum H) (B : H →L[ℂ] H) (v : H) :
    Integrable (integrand V B v) :=
  ((profile.cont 0).smul ((V.cont B v).comp
    (continuous_id.smul continuous_const))).integrable_of_hasCompactSupport
      ((profile.supp 0).smul_right)

variable [CompleteSpace H]

def D3.average (V : Vacuum H) (B : H →L[ℂ] H) : H →L[ℂ] H :=
  LinearMap.mkContinuous ({
    toFun := fun v => ∫ t, integrand V B v t
    map_add' := by
      intro v w
      rw [← integral_add (integrand_int V B v) (integrand_int V B w)]
      simp only [integrand, map_add, smul_add]
    map_smul' := by
      intro z v
      simp only [RingHom.id_apply, integrand, map_smul]
      rw [← integral_smul]
      exact integral_congr_ae (Eventually.of_forall fun _ => smul_comm _ _ _)
    } : H →ₗ[ℂ] H) ‖B‖ (by
      intro v
      have h := convolution_L1 volume (profile.f 0)
        ((profile.cont 0).integrable_of_hasCompactSupport (profile.supp 0))
        (U := fun t => V.translate B (timeVec t) v) (M := ‖B‖ * ‖v‖)
        (fun t => (V.translate B _).le_of_opNorm_le
          (block_norm _ _ _ (V.contract _) (V.contract _)) _)
      rw [show (∫ t, ‖profile.f 0 t‖) = 1 from prices_zero, one_mul] at h
      exact h)

theorem D3.average_at (V : Vacuum H) (B : H →L[ℂ] H) (u v : H) (x : Spacetime) :
    ⟪u,V.translate (average V B) x v⟫_ℂ =
      ∫ t, profile.f 0 t * ⟪u,V.translate B (x + timeVec t) v⟫_ℂ := by
  rw [Vacuum.translate, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply,
    ← neg_neg x, ← V.adj, neg_neg]
  change ⟪V.U (-x) u,∫ t, integrand V B (V.U (-x) v) t⟫_ℂ = _
  rw [← integral_inner (integrand_int V B _)]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [integrand, inner_smul_right, V.adj, neg_neg, Vacuum.translate,
    neg_add_rev, V.add, ContinuousLinearMap.mul_apply, map_smul]

theorem D3.average_sym (V : Vacuum H) {B : H →L[ℂ] H} (hb : ∀ u v, ⟪B u,v⟫_ℂ = ⟪u,B v⟫_ℂ)
    (u v : H) (x : Spacetime) :
    ⟪V.translate (average V B) x u,v⟫_ℂ = ⟪u,V.translate (average V B) x v⟫_ℂ := by
  rw [← inner_conj_symm, average_at, average_at, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  have hr : conj (profile.f 0 t) = profile.f 0 t := Complex.conj_ofReal _
  dsimp only
  rw [map_mul, hr, inner_conj_symm]
  simp only [Vacuum.translate, ContinuousLinearMap.mul_apply]
  rw [V.adj,hb]
  have e (y : Spacetime) (a b : H) : ⟪a,V.U y b⟫_ℂ = ⟪V.U (-y) a,b⟫_ℂ := by
    rw [V.adj,neg_neg]
  rw [e _ u]

theorem D3.average_expect (V : Vacuum H) (B : H →L[ℂ] H) :
    V.expect (average V B) = V.expect B := by
  have h := average_at V B V.Ω V.Ω 0
  have eq (A : H →L[ℂ] H) (x : Spacetime) :
      ⟪V.Ω,V.translate A x V.Ω⟫_ℂ = ⟪V.Ω,A V.Ω⟫_ℂ := by
    rw [Vacuum.translate, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply,
      V.fixed, ← neg_neg x, ← V.adj, V.fixed]
  simp only [eq, integral_mul_const, profile_mass, one_mul] at h
  exact h

/-! Time integration by parts on matrix elements. -/

def D3.pair (V : Vacuum H) (B : H →L[ℂ] H) (x : Spacetime) (j : ℕ) (u v : D) :=
  ∫ t, profile.f j t * D3.matrix V B u v (x + timeVec t)

omit [CompleteSpace H] in
theorem D3.pair_bound (V : Vacuum H) {B : H →L[ℂ] H} (hb : ‖B‖ ≤ 1)
    (x : Spacetime) (j : ℕ) (u v : D) :
    ‖pair V B x j u v‖ ≤ prices j * (‖u‖ * ‖v‖) := by
  apply convolution_L1 volume (profile.f j)
    ((profile.cont j).integrable_of_hasCompactSupport (profile.supp j))
  intro t
  refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  have h : ‖V.translate B (x + timeVec t)‖ ≤ 1 :=
    (block_norm _ _ _ (V.contract _) (V.contract _)).trans hb
  simpa using (V.translate B _).le_of_opNorm_le h (v : H)

omit [CompleteSpace H] in
theorem D3.Units.pair_step (m : Units V S P Γ) (B : H →L[ℂ] H)
    (x : Spacetime) (j : ℕ) (u v : D) :
    pair V B x j (weight S u) v - pair V B x j u (weight S v) =
      Complex.I * pair V B x (j+1) u v := by
  let g (a b : D) (t : ℝ) := D3.matrix V B a b (x + timeVec t)
  let U := g (weight S u) v
  let W := g u (weight S v)
  let h := fun t => Complex.I * (U t - W t)
  have cg (a b : D) : Continuous (g a b) :=
    (m.diff B a b).continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
  have dg (t : ℝ) : HasLineDerivAt ℝ (g u v) (h t) t 1 := by
    have d := m.ward B u v (x + timeVec t) (coord 0)
    rw [momentum_coord] at d
    have he : U t - W t = D3.matrix V B (S.P 0 u) v (x + timeVec t) -
        D3.matrix V B u (S.P 0 v) (x + timeVec t) := by
      simp only [U,W,g,weight,LinearMap.add_apply,Module.End.one_apply,D3.matrix,
        Submodule.coe_add,inner_add_left,map_add,inner_add_right]
      abel
    unfold h
    rw [he]
    unfold HasLineDerivAt at d ⊢
    simpa only [g,timeVec,smul_eq_mul,mul_one,add_smul,add_assoc] using d
  have ints (k : ℕ) {f : ℝ → ℂ} (cf : Continuous f) :
      Integrable (fun t => profile.f k t * f t) :=
    ((profile.cont k).mul cf).integrable_of_hasCompactSupport ((profile.supp k).mul_right)
  have ch : Continuous h := continuous_const.mul ((cg _ _).sub (cg _ _))
  have e := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.lsmul ℝ ℂ) (μ := volume)
    (ints (j+1) (cg u v)) (ints j ch) (ints j (cg u v)) (profile.diff j) dg
  change (∫ t, profile.f j t * (Complex.I * (U t - W t))) =
    -pair V B x (j+1) u v at e
  have fact (t) : profile.f j t * (Complex.I * (U t - W t)) =
      Complex.I * (profile.f j t * U t - profile.f j t * W t) := by ring
  simp_rw [fact] at e
  rw [integral_const_mul] at e
  rw [integral_sub (ints j (cg (weight S u) v)) (ints j (cg u (weight S v)))] at e
  apply mul_left_cancel₀ Complex.I_ne_zero
  rw [← mul_assoc Complex.I Complex.I, Complex.I_mul_I, neg_one_mul]
  exact e

/-- The weak characterization of the intersection of the domains of
powers of N. This holds when D is a core for every self-adjoint power
and all vectors in every power domain belong to D. -/
def D3.SmoothDomain (N : Module.End ℂ D) : Prop :=
  ∀ v : H, (∀ j : ℕ, ∃ C : ℝ, ∀ u : D,
    ‖⟪((N^j) u : H),v⟫_ℂ‖ ≤ C * ‖u‖) → v ∈ D

omit [CompleteSpace H] in
theorem D3.Units.pair_powers (m : Units V S P Γ) {B : H →L[ℂ] H} (hb : ‖B‖ ≤ 1)
    (x : Spacetime) (j k : ℕ) (v : D) :
    ∃ C : ℝ, ∀ u : D, ‖pair V B x k ((weight S ^ j) u) v‖ ≤ C * ‖u‖ := by
  induction j generalizing k v with
  | zero =>
    refine ⟨prices k * ‖v‖, fun u => ?_⟩
    rw [pow_zero, Module.End.one_apply, mul_right_comm, mul_assoc]
    exact pair_bound V hb x k u v
  | succ j ih =>
    obtain ⟨a,ha⟩ := ih k (weight S v)
    obtain ⟨b,hb'⟩ := ih (k+1) v
    refine ⟨b+a,fun u => ?_⟩
    rw [pow_succ', Module.End.mul_apply,
      sub_eq_iff_eq_add.mp (m.pair_step B x k ((weight S ^ j) u) v), add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ (ha u))
    rw [norm_mul,Complex.norm_I,one_mul]
    exact hb' u

theorem D3.Units.average_domain (m : Units V S P Γ) (core : SmoothDomain (weight S))
    {B : H →L[ℂ] H} (hb : ‖B‖ ≤ 1) (x : Spacetime) (v : D) :
    V.translate (average V B) x v ∈ D := by
  apply core
  intro j
  obtain ⟨C,h⟩ := m.pair_powers hb x j 0 v
  refine ⟨C,fun u => ?_⟩
  rw [average_at]
  exact h u

def D3.Units.onDomain (m : Units V S P Γ) (core : SmoothDomain (weight S))
    {B : H →L[ℂ] H} (hb : ‖B‖ ≤ 1) (x : Spacetime) : Module.End ℂ D :=
  (((V.translate (average V B) x).toLinearMap).comp D.subtype).codRestrict D
    (m.average_domain core hb x)

theorem D3.Units.jets (m : Units V S P Γ) (core : SmoothDomain (weight S))
    {B : H →L[ℂ] H} (hb : ‖B‖ ≤ 1) (x : Spacetime) (j : ℕ) (u v : D) :
    ⟪u, (bracket (weight S))^[j] (m.onDomain core hb x) v⟫_ℂ =
    Complex.I ^ j * pair V B x j u v := by
  induction j generalizing u v with
  | zero =>
    rw [pow_zero,one_mul]
    exact average_at V B u v x
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    let A := (bracket (weight S))^[j] (m.onDomain core hb x)
    change ⟪u,weight S (A v) - A (weight S v)⟫_ℂ = _
    rw [inner_sub_right, ← m.scale.symm, ih, ih, ← mul_sub, m.pair_step, pow_succ, mul_assoc]

theorem D3.Units.smoothCost (m : Units V S P Γ) (core : SmoothDomain (weight S))
    {B : H →L[ℂ] H} (hb : ‖B‖ ≤ 1) (x : Spacetime) :
    SmoothCost (weight S) (m.onDomain core hb x) prices := by
  intro j v
  let w := (bracket (weight S))^[j] (m.onDomain core hb x) v
  have hp := prices_nonneg j
  by_cases hw : w = 0
  · change ‖w‖ ≤ _
    rw [hw,norm_zero]
    positivity
  have e := m.jets core hb x j w v
  change ⟪w,w⟫_ℂ = _ at e
  have h := Complex.re_le_norm ⟪w,w⟫_ℂ
  rw [self_re,e,norm_mul,norm_pow,Complex.norm_I,one_pow,one_mul] at h
  have t := h.trans (pair_bound V hb x j w v)
  rw [sq, mul_left_comm (prices j)] at t
  exact le_of_mul_le_mul_left t (norm_pos_iff.mpr hw)

/-! ## Local algebras

The even part is specified by a family of bounded commutant tests
(including the parity test). The full local algebra is generated by
closed homogeneous fields. The field variation belongs to the same
local family, whereas no charge variation of a bounded operator is
assumed affiliated.
-/

def D3.EvenLocal (T : Set (H →L[ℂ] H)) (B : H →L[ℂ] H) :=
  ∀ U ∈ T, U * B = B * U

def D3.Separated (x y : Spacetime) : Prop :=
  ∃ i : Fin 3, 4 + |x 0 - y 0| < |x i.succ - y i.succ|

theorem D3.Apart.neighborhood {x y : Spacetime} (h : Apart 6 x y) (t : Spacetime) :
    ∀ᶠ s : ℝ in 𝓝 0, Separated (x + s • t) y := by
  obtain ⟨hx,i,hi⟩ := h
  have h0 : 4 + |(x + (0:ℝ) • t) 0 - y 0| < |(x + (0:ℝ) • t) i.succ - y i.succ| := by
    simp only [zero_smul,add_zero,hx,sub_self,abs_zero,add_zero]
    linarith
  have hl : Continuous (fun s : ℝ => 4 + |(x + s • t) 0 - y 0|) := by fun_prop
  have hr : Continuous (fun s : ℝ => |(x + s • t) i.succ - y i.succ|) := by fun_prop
  obtain ⟨z,ha,hb⟩ := exists_between h0
  filter_upwards [(hl.tendsto 0).eventually (gt_mem_nhds ha),
    (hr.tendsto 0).eventually (lt_mem_nhds hb)] with s hs ht
  exact ⟨i,lt_trans hs ht⟩

/-- Only the unit cone, its time translates in a short interval, and
translations of the doubled cone are needed. -/
structure D3.Net (V : Vacuum H) (S : Superalgebra D) (Γ : Module.End ℂ D) where
  innerTests : Set (H →L[ℂ] H)
  outerTests : Spacetime → Set (H →L[ℂ] H)
  fields : Spacetime → Set (Module.End ℂ D)
  star : ∀ U ∈ innerTests, ContinuousLinearMap.adjoint U ∈ innerTests
  inclusion : ∀ B, EvenLocal innerTests B → ∀ t : ℝ, ‖t‖ ≤ 1/16 →
    EvenLocal (outerTests 0) (V.translate B (timeVec t))
  translate : ∀ B, EvenLocal (outerTests 0) B → ∀ x,
    EvenLocal (outerTests x) (V.translate B x)
  even : ∀ x B, EvenLocal (outerTests x) B → ∀ A : Module.End ℂ D,
    (∀ u : D, B u = (A u : H)) → Commute Γ A
  generate : ∀ x B, EvenLocal (outerTests x) B → Generated (fields x) B
  cyclic : Dense {v : H | ∃ B : H →L[ℂ] H, v = B V.Ω ∧ ∃ R : ℝ,
    ∀ x : Spacetime, R + |x 0| ≤ x 1 → B ∈ outerTests x}
  localize : ∀ x y, Separated x y → ∀ B, EvenLocal (outerTests x) B → B ∈ outerTests y
  energy : ∀ x F, F ∈ fields x → FieldsBounded (weight S) F
  graded : ∀ x F, F ∈ fields x → ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧
    F * Γ = σ • (Γ * F) ∧ ∀ z w, realCharge S z w * F - σ • (F * realCharge S z w) ∈ fields x
  closed : ∀ x F, F ∈ fields x → ∀ v w : D, ((v : H),(w : H)) ∈ (D3.graph F).topologicalClosure →
    w = F v
  affiliated : ∀ x y, Separated x y → ∀ B, EvenLocal (outerTests x) B →
    ∀ F ∈ fields y, Preserves F B

theorem D3.short_support {t : ℝ} (ht : profile.f 0 t ≠ 0) : ‖t‖ ≤ 1/16 := by
  have he : t ∈ Function.support (bump.normed volume) := by
    intro h
    apply ht
    change ((bump.normed volume t : ℝ) : ℂ) = 0
    rw [h,Complex.ofReal_zero]
  rw [bump.support_normed_eq, Metric.mem_ball, dist_zero_right] at he
  exact he.le

theorem D3.Net.average_mem (N : Net V S Γ) {B : H →L[ℂ] H} (hb : EvenLocal N.innerTests B) :
    EvenLocal (N.outerTests 0) (average V B) := by
  intro U hu
  apply ContinuousLinearMap.ext
  intro v
  change U (∫ t, integrand V B v t) = ∫ t, integrand V B (U v) t
  rw [← U.integral_comp_comm (integrand_int V B v)]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [integrand, map_smul]
  by_cases ht : profile.f 0 t = 0
  · simp [ht]
  rw [← ContinuousLinearMap.mul_apply, N.inclusion B hb t (short_support ht) U hu]
  rfl

theorem D3.Net.locality (N : Net V S Γ) {B : H →L[ℂ] H} (hb : EvenLocal N.innerTests B)
    {A : Spacetime → Module.End ℂ D}
    (read : ∀ x (v : D), V.translate (average V B) x v = (A x v : H)) :
    Local V S Γ (average V B) A 6 := by
  have mem := N.translate _ (N.average_mem hb)
  refine ⟨read,fun x => N.even x _ (mem x) _ (read x), ?_, ?_, ?_⟩
  · apply N.cyclic.mono
    rintro _ ⟨C,rfl,R,far⟩
    exact ⟨C,rfl,R,fun x hx => Eq.symm (mem x C (far x hx))⟩
  · intro x y h t
    filter_upwards [h.neighborhood t] with s hs
    have e := mem y _ (N.localize _ _ hs _ (mem _))
    change A y * A (x+s • t) = A (x+s • t) * A y
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    rw [Module.End.mul_apply, Module.End.mul_apply, ← read, ← read, ← read, ← read,
      ← ContinuousLinearMap.mul_apply, ← ContinuousLinearMap.mul_apply, e]
  · intro x y h
    have sep : Separated x y := by
      obtain ⟨he,i,hi⟩ := h
      refine ⟨i,?_⟩
      rw [he,sub_self,abs_zero]
      linarith
    have comm (F) (hf : F ∈ N.fields y) : Commute (A x) F := by
      change A x * F = F * A x
      apply LinearMap.ext
      intro v
      apply N.closed y F hf
      have e := N.affiliated x y sep _ (mem x) F hf ((v : H),(F v : H))
        ((D3.graph F).le_topologicalClosure ⟨v,rfl⟩)
      dsimp only at e
      rw [read,read] at e
      exact e
    refine ⟨N.fields y,N.generate y _ (mem y),N.energy y,?_⟩
    intro F hf z w
    obtain ⟨σ,hσ,sign,hvar⟩ := N.graded y F hf
    exact ⟨σ,hσ,sign,comm F hf,comm _ (hvar z w)⟩

theorem D3.Net.smoothed (N : Net V S Γ) (m : Units V S P Γ)
    (core : SmoothDomain (weight S)) {B : H →L[ℂ] H}
    (hb : EvenLocal N.innerTests B) (hn : ‖B‖ ≤ 1) (hs : ContinuousLinearMap.adjoint B = B) :
    Smoothed V S Γ (average V B) (m.onDomain core hn) 6 prices := by
  refine ⟨N.locality hb (fun _ _ => rfl),?_,m.smoothCost core hn⟩
  intro x u v
  exact average_sym V (B := B) (by
    intro a b
    rw [← ContinuousLinearMap.adjoint_inner_right,hs]) u v x

/-! ## Removing the compact average and taking complex linear combinations -/

theorem D3.average_center (V : Vacuum H) (B : H →L[ℂ] H) (u v : H) :
    ⟪u,V.center (average V B) v⟫_ℂ =
      ∫ t, profile.f 0 t * ⟪u,V.translate (V.center B) (timeVec t) v⟫_ℂ := by
  have h := average_at V B u v 0
  have hzero : V.translate (average V B) 0 = average V B := by
    simp only [Vacuum.translate, neg_zero, V.zero, one_mul, mul_one]
  rw [hzero] at h
  simp only [zero_add] at h
  have hi : Integrable (fun t => profile.f 0 t * ⟪u,V.translate B (timeVec t) v⟫_ℂ) :=
    ((profile.cont 0).mul (continuous_const.inner ((V.cont B v).comp
      (continuous_id.smul continuous_const)))).integrable_of_hasCompactSupport
        ((profile.supp 0).mul_right)
  have hj := ((profile.cont 0).integrable_of_hasCompactSupport (profile.supp 0)
    (μ := volume)).mul_const (V.expect B * ⟪u,v⟫_ℂ)
  simp only [V.translation_sub, inner_sub_right, inner_smul_right, mul_sub]
  rw [integral_sub hi hj, integral_mul_const, profile_mass, one_mul, ← h,
    Vacuum.center, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply, inner_sub_right, inner_smul_right, average_expect]

theorem D3.remove_average (m : Units V S P Γ) (he : 0 ≤ e) (hle : e ≤ 1)
    (B : H →L[ℂ] H) :
    ‖compression P e (V.center B)‖ ≤ 2 * ‖compression P e (V.center (average V B))‖ := by
  let X := compression P e (V.center B)
  let Y := compression P e (V.center (average V B))
  have goal : ‖X-Y‖ ≤ ‖X‖ / 2 := by
    refine matrix_norm _ (by positivity) (fun u v => ?_)
    let f := D3.matrix V (V.center B) (m.cut.core he u) (m.cut.core he v)
    let K := ‖X‖ / 2 * (‖u‖ * ‖v‖)
    have hi := (profile.cont 0).integrable_of_hasCompactSupport (profile.supp 0)
      (μ := volume)
    have hf : Continuous (fun t => f (timeVec t)) :=
      (m.diff _ _ _).continuous.comp (continuous_id.smul continuous_const)
    have hj : Integrable (fun t => profile.f 0 t * f (timeVec t)) :=
      ((profile.cont 0).mul hf).integrable_of_hasCompactSupport (profile.supp 0).mul_right
    have eq : ⟪u,(X-Y) v⟫_ℂ = ∫ t, profile.f 0 t * (f 0 - f (timeVec t)) := by
      simp_rw [mul_sub]
      rw [integral_sub (hi.mul_const _) hj, integral_mul_const, profile_mass, one_mul,
        ContinuousLinearMap.sub_apply, inner_sub_right]
      simp only [X, Y, compression, ContinuousLinearMap.mul_apply,
        ← m.cut.hermitian e he, average_center]
      have h0 : V.translate (V.center B) 0 = V.center B := by
        simp [Vacuum.translate, V.zero]
      simp only [f,D3.matrix,h0]
      rfl
    rw [eq]
    refine (norm_integral_le_of_norm_le (hi.norm.mul_const K) ?_).trans_eq ?_
    · filter_upwards with t
      by_cases ht : profile.f 0 t = 0
      · simp [ht]
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      have h := m.difference he (V.center B) u v 0 (timeVec t)
      rw [zero_sub, norm_neg] at h
      have ht' : ‖timeVec t‖ ≤ (1:ℝ)/16 := by
        rw [timeVec,norm_smul]
        refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (short_support ht)
        apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
        intro i
        unfold coord
        split <;> simp
      have ht'' : e * ‖timeVec t‖ ≤ 1/16 :=
        (mul_le_of_le_one_left (norm_nonneg _) hle).trans ht'
      refine h.trans ?_
      change 8*e*‖X‖*(‖u‖*‖v‖)*‖timeVec t‖ ≤ ‖X‖/2*(‖u‖*‖v‖)
      linarith [mul_le_mul_of_nonneg_right ht'' (by positivity : 0 ≤ ‖X‖*(‖u‖*‖v‖))]
    · rw [integral_mul_const, show (∫ t, ‖profile.f 0 t‖) = 1 from prices_zero, one_mul]
  change ‖X‖ ≤ 2 * ‖Y‖
  linarith [norm_sub_norm_le X Y]

def D3.hermitianCost := 2 * smoothConstant 6 prices

theorem D3.hermitian_small (m : Units V S P Γ) (core : SmoothDomain (weight S))
    (N : Net V S Γ) {B : H →L[ℂ] H} (hb : EvenLocal N.innerTests B)
    (hn : ‖B‖ ≤ 1) (hs : ContinuousLinearMap.adjoint B = B) (he : 0 < e) (hle : e ≤ 1) :
    ‖compression P e (V.center B)‖ ≤ hermitianCost * e := by
  rw [hermitianCost, mul_assoc]
  exact (remove_average m he.le hle B).trans
    (mul_le_mul_of_nonneg_left (smooth_bound m (N.smoothed m core hb hn hs)
      prices_nonneg (by norm_num) he hle) (by norm_num))

def D3.realPart (B : H →L[ℂ] H) :=
  (1/2 : ℂ) • (B + ContinuousLinearMap.adjoint B)

def D3.imagPart (B : H →L[ℂ] H) :=
  (-Complex.I/2) • (B - ContinuousLinearMap.adjoint B)

omit [CompleteSpace H] in
private theorem op_smul (z : ℂ) (B : H →L[ℂ] H) : ‖z • B‖ = ‖z‖ * ‖B‖ :=
  norm_smul z B

theorem D3.parts (B : H →L[ℂ] H) (hb : ‖B‖ ≤ 1) :
    ContinuousLinearMap.adjoint (realPart B) = realPart B ∧
    ContinuousLinearMap.adjoint (imagPart B) = imagPart B ∧
    ‖realPart B‖ ≤ 1 ∧ ‖imagPart B‖ ≤ 1 ∧
    realPart B + Complex.I • imagPart B = B := by
  have h : ‖ContinuousLinearMap.adjoint B‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint.norm_map]; exact hb
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold realPart
    rw [map_smulₛₗ,map_add,ContinuousLinearMap.adjoint_adjoint,add_comm]
    simp only [map_div₀,map_one,map_ofNat]
  · unfold imagPart
    rw [map_smulₛₗ,map_sub,ContinuousLinearMap.adjoint_adjoint]
    simp only [map_div₀,map_neg,Complex.conj_I,map_ofNat,neg_neg]
    module
  · rw [realPart,op_smul,norm_div]
    norm_num
    linarith [norm_add_le B (ContinuousLinearMap.adjoint B)]
  · rw [imagPart,op_smul,norm_div,norm_neg,Complex.norm_I]
    norm_num
    linarith [norm_sub_le B (ContinuousLinearMap.adjoint B)]
  · unfold realPart imagPart
    match_scalars <;> ring_nf <;> norm_num [Complex.I_sq]

theorem D3.Net.parts_local (N : Net V S Γ) {B : H →L[ℂ] H}
    (h : EvenLocal N.innerTests B) :
    EvenLocal N.innerTests (realPart B) ∧ EvenLocal N.innerTests (imagPart B) := by
  have hadj : EvenLocal N.innerTests (ContinuousLinearMap.adjoint B) := by
    intro U hu
    have hh := congrArg ContinuousLinearMap.adjoint (h _ (N.star U hu))
    change ContinuousLinearMap.adjoint ((ContinuousLinearMap.adjoint U).comp B) =
      ContinuousLinearMap.adjoint (B.comp (ContinuousLinearMap.adjoint U)) at hh
    rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint] at hh
    exact hh.symm
  constructor
  · intro U hu
    rw [realPart,mul_smul_comm,smul_mul_assoc,mul_add,add_mul,h U hu,hadj U hu]
  · intro U hu
    rw [imagPart,mul_smul_comm,smul_mul_assoc,mul_sub,sub_mul,h U hu,hadj U hu]

def D3.measurementCost := 2 * hermitianCost

theorem D3.measurementCost_pos : 0 < measurementCost := by
  unfold measurementCost hermitianCost smoothConstant gridCost cost
  rw [prices_zero]
  have := prices_nonneg 1
  positivity

theorem D3.measurementCost_nonneg : 0 ≤ measurementCost := measurementCost_pos.le

theorem D3.unit_measurement (m : Units V S P Γ) (core : SmoothDomain (weight S))
    (N : Net V S Γ) {B : H →L[ℂ] H} (hb : EvenLocal N.innerTests B)
    (hn : ‖B‖ ≤ 1) (he : 0 < e) (hle : e ≤ 1) :
    ‖compression P e (V.center B)‖ ≤ measurementCost * e := by
  obtain ⟨sr,si,nr,ni,eq⟩ := parts B hn
  obtain ⟨lr,li⟩ := N.parts_local hb
  have h := hermitian_small m core N lr nr sr he hle
  have k := hermitian_small m core N li ni si he hle
  have dec : compression P e (V.center B) =
      compression P e (V.center (realPart B)) +
      Complex.I • compression P e (V.center (imagPart B)) := by
    have ce : V.center B = V.center (realPart B) + Complex.I • V.center (imagPart B) := by
      nth_rw 1 [← eq]
      simp only [Vacuum.center, Vacuum.expect, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, inner_add_right, inner_smul_right]
      module
    rw [ce,compression,compression,compression,mul_add,add_mul,mul_smul_comm,smul_mul_assoc]
  rw [dec]
  refine (norm_add_le _ _).trans ?_
  rw [op_smul, Complex.norm_I, one_mul, measurementCost, mul_assoc, two_mul]
  exact add_le_add h k

/-! ## Changing units without changing the Hilbert space

At radius r the Hamiltonian is rH, the supercharges are multiplied by
sqrt r, and the band at L is exactly the physical band at L/r.
-/
section Rescale
variable {r : ℝ}

def D3.dilate (V : Vacuum H) (hr : 0 < r) : Vacuum H where
  Ω := V.Ω
  unit := V.unit
  U x := V.U (r • x)
  strong v := (V.strong v).comp (continuous_const.smul continuous_id)
  zero := by rw [smul_zero,V.zero]
  add x y := by rw [smul_add,V.add]
  contract _ := V.contract _
  adj x v w := by rw [V.adj,smul_neg]
  fixed _ := V.fixed _
  unique v h := V.unique v fun x => by simpa [smul_inv_smul₀ hr.ne'] using h (r⁻¹ • x)

omit [CompleteSpace H] in
private theorem bispinor_scale (S : Superalgebra D) (r : ℝ) (i j : Fin 2) :
    bispinor (fun k => (r : ℂ) • S.P k) i j = (r : ℂ) • bispinor S.P i j := by
  unfold bispinor
  split_ifs <;> module

omit [CompleteSpace H] in
private theorem scale_product (X Y : Module.End ℂ D) (hr : 0 < r) :
    ((Real.sqrt r : ℂ) • X) * ((Real.sqrt r : ℂ) • Y) =
      (r : ℂ) • (X * Y) := by
  rw [smul_mul_assoc,mul_smul_comm,smul_smul,← Complex.ofReal_mul,Real.mul_self_sqrt hr.le]

def D3.rescale (S : Superalgebra D) (hr : 0 < r) : Superalgebra D where
  dense := S.dense
  P k := (r : ℂ) • S.P k
  Q i := (Real.sqrt r : ℂ) • S.Q i
  bar i := (Real.sqrt r : ℂ) • S.bar i
  adj i x y := by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, S.adj]
  mixed i j := by
    rw [scale_product _ _ hr, scale_product _ _ hr, ← smul_add, S.mixed, bispinor_scale]
    module
  qq i j := by rw [scale_product _ _ hr, scale_product _ _ hr, ← smul_add, S.qq, smul_zero]
  bb i j := by rw [scale_product _ _ hr, scale_product _ _ hr, ← smul_add, S.bb, smul_zero]
  commQ i j := ((S.commQ i j).smul_left _).smul_right _
  commBar i j := ((S.commBar i j).smul_left _).smul_right _

def D3.scaledCut (P : ℝ → H →L[ℂ] H) (r L : ℝ) := P (L/r)

omit [CompleteSpace H] in
theorem D3.scaled_norm (r : ℝ) (hr : 0 ≤ r) (x : D) :
    ‖(r : ℂ) • x‖ = r * ‖x‖ := by
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hr]

omit [CompleteSpace H] in
theorem D3.cut_rescale (p : EnergyCut (S.P 0) P) (hr : 0 < r) :
    EnergyCut ((rescale S hr).P 0) (scaledCut P r) where
  domain L h := p.domain _ (div_nonneg h hr.le)
  contract L h := p.contract _ (div_nonneg h hr.le)
  hermitian L h := p.hermitian _ (div_nonneg h hr.le)
  idem L h := p.idem _ (div_nonneg h hr.le)
  reduce L h x := by
    simp only [scaledCut,rescale,LinearMap.smul_apply,Submodule.coe_smul,map_smul,
      p.reduce _ (div_nonneg h hr.le)]
  low L h x hx := by
    have b := p.low (L/r) (div_nonneg h hr.le) x hx
    change ‖(r : ℂ) • S.P 0 x‖ ≤ _
    rw [scaled_norm r hr.le]
    refine (mul_le_mul_of_nonneg_left b hr.le).trans_eq ?_
    field_simp
  high L h x := by
    have b := p.high (L/r) (div_nonneg h hr.le) x
    simp only [rescale,scaledCut,LinearMap.smul_apply,Submodule.coe_smul,map_smul]
    rw [← smul_sub,norm_smul,Complex.norm_real,Real.norm_of_nonneg hr.le]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left b hr.le)
    field_simp
  right L h x hx := by
    apply p.right _ (div_nonneg h hr.le)
    intro F hF
    have he : L < F*r := (div_lt_iff₀ hr).mp hF
    simpa only [scaledCut,mul_div_cancel_right₀ _ hr.ne'] using hx (F*r) he

omit [CompleteSpace H] in
theorem D3.rescale_charge (S : Superalgebra D) (hr : 0 < r) (z w : ℂ) :
    realCharge (rescale S hr) z w = (Real.sqrt r : ℂ) • realCharge S z w := by
  simp only [realCharge,rescale]
  module

omit [CompleteSpace H] in
theorem D3.rescale_momentum (S : Superalgebra D) (hr : 0 < r) (v : Spacetime) :
    momentum (rescale S hr) v = momentum S (r • v) := by
  unfold momentum
  apply Finset.sum_congr rfl
  intro i _
  simp only [rescale, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, smul_smul,mul_comm]

omit [CompleteSpace H] in
theorem D3.Units.rescaled (m : Units V S P Γ) (hr : 0 < r) :
    Units (dilate V hr) (rescale S hr) (scaledCut P r) Γ where
  cut := cut_rescale m.cut hr
  parity := by
    refine ⟨m.parity.symm,m.parity.inv,?_⟩
    have hc := m.parity.energy.eq
    rw [weight, add_mul, mul_add, one_mul, mul_one] at hc
    exact (Commute.one_left Γ).add_left
      ((show Commute (S.P 0) Γ from add_left_cancel hc).smul_left (r : ℂ))
  odd z w := by
    rw [rescale_charge,mul_smul_comm,smul_mul_assoc,m.odd,smul_neg]
  generator u t := by
    rw [rescale_momentum]
    have h := m.generator u (r • t)
    unfold HasLineDerivAt at h ⊢
    simp only [D3.vector,dilate,zero_add,smul_neg,smul_comm r]
    simpa only [D3.vector,zero_add] using h

end Rescale

/-! ## Identifying the smooth domain at every radius -/

/-- One direction of D = intersection of all energy domains, phrased
using the actual spectral cutoffs. No differentiability or locality
of bounded measurements is contained in this assumption. -/
def D3.EnergyDomain (S : Superalgebra D) {P : ℝ → H →L[ℂ] H} (p : EnergyCut (S.P 0) P) : Prop :=
  ∀ v : H, (∀ j : ℕ, ∃ C : ℝ, ∀ E (hE : 0 ≤ E), ‖(weight S ^ j) (p.core hE v)‖ ≤ C) → v ∈ D

omit [CompleteSpace H] in
theorem D3.Units.energy_iff (m : Units V S P Γ) (hd : EnergyDomain S m.cut) (v : H) :
    v ∈ D ↔ ∀ j : ℕ, ∃ C : ℝ, ∀ E (hE : 0 ≤ E),
      ‖(weight S ^ j) (m.cut.core hE v)‖ ≤ C := by
  refine ⟨fun hv j => ?_,hd v⟩
  let u : D := ⟨v,hv⟩
  refine ⟨‖(weight S ^ j) u‖,fun E hE => ?_⟩
  change ‖(weight S ^ j) (m.cut.core hE (u : H))‖ ≤ _
  rw [← power_reduce]
  exact m.cut.core_contract hE _

omit [CompleteSpace H] in
theorem D3.Sym.power (hs : D3.Sym A) (j : ℕ) : D3.Sym (A ^ j) := by
  induction j with
  | zero => intro u v; simp
  | succ j ih =>
    intro u v
    conv_lhs => rw [pow_succ',Module.End.mul_apply,hs,ih]
    rw [pow_succ,Module.End.mul_apply]

omit [CompleteSpace H] in
theorem D3.Units.smooth_domain (m : Units V S P Γ) (hd : EnergyDomain S m.cut) :
    SmoothDomain (weight S) := by
  intro v hv
  apply hd v
  intro j
  obtain ⟨C,hC⟩ := hv j
  refine ⟨max C 0,fun E hE => ?_⟩
  let w := (weight S ^ j) (m.cut.core hE v)
  change ‖w‖ ≤ _
  by_cases hw : w = 0
  · rw [hw,norm_zero]
    exact le_max_right _ _
  have fixed : m.cut.core hE (w : H) = w := by
    unfold w
    rw [power_reduce]
    exact congrArg (weight S ^ j) (Subtype.ext (m.cut.core_fixed hE v))
  have he : ⟪((weight S ^ j) w : H),v⟫_ℂ = ⟪w,w⟫_ℂ := by
    have hp : P E ((weight S ^ j) w) = ((weight S ^ j) w : H) :=
      congrArg Subtype.val ((power_reduce S m.cut hE w j).trans (congrArg _ fixed))
    rw [← hp,m.cut.hermitian E hE]
    exact (weight_sym S (m.symm 0)).power j w (m.cut.core hE v)
  have h := (Complex.re_le_norm _).trans (hC w)
  rw [he,self_re,sq] at h
  exact (le_of_mul_le_mul_right h (norm_pos_iff.mpr hw)).trans (le_max_left _ _)

omit [CompleteSpace H] in
/-- The adjoint pairing on the dense domain makes the ambient graph
closure single-valued, even over vectors outside the initial domain. -/
theorem D3.graph_unique {J : Module.End ℂ D} (hd : Dense (D : Set H))
    (dual : ∀ a b : D, ⟪F a,b⟫_ℂ = ⟪a,J b⟫_ℂ) {u v w : H}
    (hv : (u,v) ∈ (D3.graph F).topologicalClosure)
    (hw : (u,w) ∈ (D3.graph F).topologicalClosure) : v = w := by
  apply hd.eq_of_inner_left
  intro y
  have sub : (D3.graph F : Set (H × H)) ⊆
      {p | ⟪p.2,(y : H)⟫_ℂ = ⟪p.1,(J y : H)⟫_ℂ} := by
    rintro _ ⟨a,rfl⟩
    exact dual a y
  have closed := closure_minimal sub (isClosed_eq (by fun_prop) (by fun_prop))
  have a : ⟪v,(y : H)⟫_ℂ = ⟪u,(J y : H)⟫_ℂ := closed hv
  have b : ⟪w,(y : H)⟫_ℂ = ⟪u,(J y : H)⟫_ℂ := closed hw
  exact a.trans b.symm

omit [CompleteSpace H] in
theorem D3.Units.preserves_core (m : Units V S P Γ) (hd : EnergyDomain S m.cut)
    (x : Spacetime) (v : D) : V.U x v ∈ D := by
  have shift (u w : D) : ⟪(weight S u : H),V.U x w⟫_ℂ = ⟪(u : H),V.U x (weight S w)⟫_ℂ := by
    simp only [weight,LinearMap.add_apply,Module.End.one_apply,Submodule.coe_add,
      inner_add_left,map_add,inner_add_right,m.move x 0]
  have move (j : ℕ) (u w : D) :
      ⟪((weight S ^ j) u : H),V.U x w⟫_ℂ = ⟪(u : H),V.U x ((weight S ^ j) w)⟫_ℂ := by
    induction j generalizing w with
    | zero => simp
    | succ j ih =>
      conv_lhs => rw [pow_succ',Module.End.mul_apply,shift,ih]
      rw [pow_succ,Module.End.mul_apply]
  apply m.smooth_domain hd
  intro j
  refine ⟨‖V.U x ((weight S ^ j) v)‖,fun u => ?_⟩
  rw [move,mul_comm]
  exact norm_inner_le_norm _ _

/-- A vector belongs to all iterated domains of the closure of N when
it starts an infinite chain in the closed graph of N on D. -/
def D3.AllPowers (N : Module.End ℂ D) (v : H) : Prop :=
  ∃ t : ℕ → H, t 0 = v ∧ ∀ j, (t j,t (j+1)) ∈ (D3.graph N).topologicalClosure

omit [CompleteSpace H] in
theorem D3.cut_nested (p : EnergyCut (S.P 0) P) {E L : ℝ} (he : 0 ≤ E)
    (hl : E ≤ L) (v : H) : P E (P L v) = P E v := by
  have h (w : H) : P L (P E w) = P E w := by
    apply p.of_powers (he.trans hl) (ψ := p.core he w) ‖p.core he w‖
    intro n
    exact (p.low_powers he (p.core_fixed he w) n).2.trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ he hl n) (norm_nonneg _))
  apply ext_inner_left ℂ
  intro u
  rw [← p.hermitian E he,← p.hermitian L (he.trans hl),h,p.hermitian E he]

/-- The high-energy tail of one extra power makes each sequence of
cutoff powers Cauchy. Its successive limits lie in a single closed graph. -/
theorem D3.Units.all_powers (m : Units V S P Γ) (v : H)
    (hv : ∀ j : ℕ, ∃ C : ℝ, ∀ E (hE : 0 ≤ E),
      ‖(weight S ^ j) (m.cut.core hE v)‖ ≤ C) : AllPowers (weight S) v := by
  let w (j n : ℕ) := (weight S ^ j) (m.cut.core (E := (n : ℝ)) (by positivity) v)
  have step (j n : ℕ) : weight S (w j n) = w (j+1) n := by
    simp only [w,pow_succ',Module.End.mul_apply]
  have project (j n k : ℕ) (hnk : n ≤ k) : P n (w j k) = (w j n : H) := by
    have hn : 0 ≤ (n : ℝ) := by positivity
    change (m.cut.core hn (w j k) : H) = _
    apply congrArg Subtype.val
    unfold w
    rw [power_reduce]
    exact congrArg (weight S ^ j) (Subtype.ext
      (cut_nested m.cut hn (show (n:ℝ) ≤ k by exact_mod_cast hnk) v))
  have converges (j : ℕ) : ∃ z : H, Tendsto (fun n => (w j n : H)) atTop (𝓝 z) := by
    apply cauchySeq_tendsto_of_complete
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨C,hC⟩ := hv (j+1)
    obtain ⟨n,hn,hnε⟩ := ((eventually_gt_atTop (0 : ℕ)).and
      ((tendsto_const_div_atTop_nhds_zero_nat (4*C)).eventually (gt_mem_nhds hε))).exists
    have hp : 0 < (n : ℝ) := by exact_mod_cast hn
    refine ⟨n,fun k hk => lt_of_le_of_lt ?_ hnε⟩
    rw [dist_eq_norm,le_div_iff₀ hp,mul_comm,← project j n k hk]
    have a : ‖weight S (w j k)‖ ≤ C := by
      rw [step]
      exact hC _ _
    have b : ‖S.P 0 (w j k)‖ ≤ 2*C := by
      have h := norm_sub_le (weight S (w j k)) (w j k)
      rw [show weight S (w j k) - w j k = S.P 0 (w j k) from
        add_sub_cancel_left _ _] at h
      rw [two_mul]
      exact h.trans (add_le_add a ((weight_expand S _).trans a))
    have d := m.cut.core_contract hp.le (S.P 0 (w j k) : H)
    change ‖P n (S.P 0 (w j k))‖ ≤ ‖S.P 0 (w j k)‖ at d
    refine (m.cut.high n hp.le _).trans ((norm_sub_le _ _).trans ?_)
    rw [Submodule.norm_coe]
    linarith only [b,d]
  choose t ht using converges
  have h0 : Tendsto (fun n : ℕ => P n v) atTop (𝓝 (t 0)) := ht 0
  refine ⟨t,?_,fun j => ?_⟩
  · apply S.dense.eq_of_inner_left
    intro u
    refine tendsto_nhds_unique_of_eventuallyEq
      (h0.inner (𝕜 := ℂ) (tendsto_const_nhds (x := (u : H))))
      ((tendsto_const_nhds (x := v)).inner (𝕜 := ℂ) (cut_limit S m.cut u)) ?_
    filter_upwards with n
    exact m.cut.hermitian _ (by positivity) v u
  · change (t j,t (j+1)) ∈ closure (D3.graph (weight S) : Set (H × H))
    apply mem_closure_of_tendsto ((ht j).prodMk_nhds (ht (j+1)))
    filter_upwards with n
    exact ⟨w j n,Prod.ext rfl (congrArg Subtype.val (step j n))⟩

/-- Equivalence with the usual maximal smooth-domain condition. This
version mentions only the graph of 1 + H and has no cutoff hypothesis
on the vector being tested. -/
theorem D3.Units.domain_iff (m : Units V S P Γ) :
    EnergyDomain S m.cut ↔ (∀ v : H, v ∈ D ↔ AllPowers (weight S) v) := by
  constructor
  · intro hd v
    refine ⟨fun hv => m.all_powers v ((m.energy_iff hd v).mp hv),?_⟩
    rintro ⟨t,rfl,ht⟩
    have pair (u : D) (j : ℕ) : ⟪(weight S u : H),t j⟫_ℂ = ⟪(u : H),t (j+1)⟫_ℂ := by
      have sub : (D3.graph (weight S) : Set (H × H)) ⊆
          {p | ⟪(weight S u : H),p.1⟫_ℂ = ⟪(u : H),p.2⟫_ℂ} := by
        rintro _ ⟨w,rfl⟩
        exact m.scale.symm u w
      exact closure_minimal sub (isClosed_eq (by fun_prop) (by fun_prop)) (ht j)
    have move (k j : ℕ) (u : D) :
        ⟪((weight S ^ k) u : H),t j⟫_ℂ = ⟪(u : H),t (j+k)⟫_ℂ := by
      induction k generalizing j with
      | zero => simp
      | succ k ih =>
        rw [pow_succ',Module.End.mul_apply,pair,ih,show j+1+k = j+(k+1) by omega]
    apply m.smooth_domain hd
    intro j
    refine ⟨‖t j‖,fun u => ?_⟩
    rw [move,zero_add,mul_comm]
    exact norm_inner_le_norm _ _
  · exact fun h v hv => (h v).mpr (m.all_powers v hv)

omit [CompleteSpace H] in
theorem D3.SmoothDomain.change_weight {M : Module.End ℂ D}
    (core : SmoothDomain N) {a b : ℂ} (eq : N = a • 1 + b • M) : SmoothDomain M := by
  intro v hv
  apply core v
  have bound (j k : ℕ) : ∃ C : ℝ, ∀ u : D,
      ‖⟪((N^j) ((M^k) u) : H),v⟫_ℂ‖ ≤ C * ‖u‖ := by
    induction j generalizing k with
    | zero => simpa only [pow_zero, Module.End.one_apply] using hv k
    | succ j ih =>
      obtain ⟨c,hc⟩ := ih k
      obtain ⟨d,hd⟩ := ih (k+1)
      refine ⟨‖a‖ * c + ‖b‖ * d,fun u => ?_⟩
      have he : N ((M^k) u) = a • ((M^k) u) + b • ((M^(k+1)) u) := by
        rw [eq,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,
          Module.End.one_apply,pow_succ',Module.End.mul_apply]
      rw [pow_succ,Module.End.mul_apply,he,map_add,map_smul,map_smul,Submodule.coe_add,
        Submodule.coe_smul,Submodule.coe_smul,inner_add_left,inner_smul_left,inner_smul_left,
        add_mul,mul_assoc,mul_assoc ‖b‖]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul,RCLike.norm_conj]
        exact mul_le_mul_of_nonneg_left (hc u) (norm_nonneg _)
      · rw [norm_mul,RCLike.norm_conj]
        exact mul_le_mul_of_nonneg_left (hd u) (norm_nonneg _)
  intro j
  simpa only [pow_zero,Module.End.one_apply] using bound j 0

omit [CompleteSpace H] in
theorem D3.SmoothDomain.rescale {r : ℝ} (core : SmoothDomain (weight S)) (hr : 0 < r) :
    SmoothDomain (weight (D3.rescale S hr)) := by
  refine core.change_weight (a := 1 - (r : ℂ)⁻¹) (b := (r : ℂ)⁻¹) ?_
  simp only [weight,D3.rescale,smul_add,smul_smul,inv_mul_cancel₀
    (show (r : ℂ) ≠ 0 by exact_mod_cast hr.ne'),one_smul]
  module

/-! ## Polynomial control for each generator

The required order may depend on the smear. We derive its existence
from the common smooth domain and the adjoint pairing. The Baire
argument takes place in a closed subspace of the countable product of H.
No continuity in the smooth topology is imposed on the field.
-/

omit [CompleteSpace H] in
private theorem blowup (unbounded : ¬FieldsBounded N F) {c : ℝ}
    (hc : 0 < c) (k : ℕ) :
    ∃ u : D, ‖(N ^ k) u‖ ≤ (1/2 : ℝ)^k ∧ ‖F u‖ = c := by
  have hn : ∃ x : D, c * 2^k * ‖(N^k) x‖ < ‖F x‖ := by
    by_contra! h
    exact unbounded ⟨k,c * 2^k,by positivity,h⟩
  obtain ⟨x,hx⟩ := hn
  have hp : 0 < ‖F x‖ := lt_of_le_of_lt (by positivity) hx
  let a := c / ‖F x‖
  have ha : 0 < a := div_pos hc hp
  refine ⟨(a : ℂ) • x,?_,?_⟩
  · rw [map_smul,scaled_norm a ha.le,div_pow,one_pow,le_div_iff₀ (by positivity)]
    unfold a
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hp,one_mul]
    linarith
  · rw [map_smul,scaled_norm a ha.le]
    exact div_mul_cancel₀ _ hp.ne'

theorem D3.field_growth (s : Scale N) (core : SmoothDomain N) {J : Module.End ℂ D}
    (dual : ∀ u v : D, ⟪F u,v⟫_ℂ = ⟪u,J v⟫_ℂ) : FieldsBounded N F := by
  let T : D →ₗ[ℂ] (ℕ → H) := LinearMap.pi fun j => D.subtype.comp (N ^ j)
  let K := (LinearMap.range T).topologicalClosure
  letI : CompleteSpace K := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  letI : IsCountablyGenerated (𝓤 K) := by
    rw [uniformity_subtype]
    infer_instance
  have at_zero (p : K) : p.1 0 ∈ D := by
    apply core
    intro j
    refine ⟨‖p.1 j‖,fun u => ?_⟩
    have sub : (LinearMap.range T : Set (ℕ → H)) ⊆
        {y | ⟪((N ^ j) u : H),y 0⟫_ℂ = ⟪(u : H),y j⟫_ℂ} := by
      rintro _ ⟨v,rfl⟩
      change ⟪(N ^ j) u,(N ^ 0) v⟫_ℂ = ⟪u,(N ^ j) v⟫_ℂ
      rw [pow_zero,Module.End.one_apply]
      exact D3.Sym.power s.symm j u v
    have eq : ⟪((N ^ j) u : H),p.1 0⟫_ℂ = ⟪(u : H),p.1 j⟫_ℂ :=
      closure_minimal sub (isClosed_eq (by fun_prop) (by fun_prop)) p.2
    rw [eq,mul_comm]
    exact norm_inner_le_norm _ _
  let balls (n : ℕ) : Set K :=
    ⋂ v : D, {p | ‖⟪p.1 0,(J v : H)⟫_ℂ‖ ≤ (n : ℝ) * ‖v‖}
  have closed (n : ℕ) : IsClosed (balls n) := by
    have h0 : Continuous (fun p : K => p.1 0) :=
      (continuous_apply 0).comp continuous_subtype_val
    exact isClosed_iInter fun v => isClosed_le (h0.inner continuous_const).norm continuous_const
  have cover : ⋃ n, balls n = Set.univ := by
    apply eq_univ_of_forall
    intro p
    let u : D := ⟨p.1 0,at_zero p⟩
    obtain ⟨n,h⟩ := exists_nat_ge ‖F u‖
    refine mem_iUnion.mpr ⟨n,mem_iInter.mpr (fun v => ?_)⟩
    change ‖⟪u,J v⟫_ℂ‖ ≤ _
    rw [← dual]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  obtain ⟨n,p,hp⟩ := nonempty_interior_of_iUnion_of_closed closed cover
  by_contra unbounded
  let c : ℝ := 2*n + 1
  have hc : 0 < c := by unfold c; positivity
  choose u small big using blowup unbounded hc
  let q (k : ℕ) : K := ⟨T (u k),(LinearMap.range T).le_topologicalClosure ⟨u k,rfl⟩⟩
  have lim : Tendsto q atTop (𝓝 0) := by
    apply tendsto_subtype_rng.mpr
    apply tendsto_pi_nhds.mpr
    intro j
    change Tendsto (fun k => ((N^j) (u k) : H)) atTop (𝓝 0)
    refine squeeze_zero_norm' ?_ (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
    filter_upwards [eventually_ge_atTop j] with k hk
    refine le_trans ?_ (small k)
    have h := s.powers (k-j) ((N^j) (u k))
    rwa [← Module.End.mul_apply,← pow_add,Nat.sub_add_cancel hk] at h
  have hand : Tendsto (fun k => p + q k) atTop (𝓝 p) := by
    simpa using (tendsto_const_nhds (x := p)).add lim
  obtain ⟨k,hk⟩ := (hand.eventually (mem_interior_iff_mem_nhds.mp hp)).exists
  have test (y : K) (hy : y ∈ balls n) (v : D) :
      ‖⟪y.1 0,(J v : H)⟫_ℂ‖ ≤ (n : ℝ) * ‖v‖ := mem_iInter.mp hy v
  let v := F (u k)
  have bd := (norm_sub_le _ _).trans (add_le_add
    (test _ hk v) (test p (interior_subset hp) v))
  rw [← inner_sub_left] at bd
  have eq : (p + q k).1 0 - p.1 0 = (u k : H) := by
    change p.1 0 + ((N^0) (u k) : H) - p.1 0 = _
    rw [pow_zero,Module.End.one_apply,add_sub_cancel_left]
  rw [eq] at bd
  change ‖⟪u k,J v⟫_ℂ‖ ≤ _ at bd
  rw [← dual] at bd
  have tt := (Complex.re_le_norm ⟪v,v⟫_ℂ).trans bd
  rw [self_re,show ‖v‖ = c from big k] at tt
  unfold c at tt
  nlinarith

/-! ## A single physical net for all centers and radii -/

def D3.SpatiallyDisjoint (R : ℝ) (x y : Spacetime) : Prop :=
  ∃ i : Fin 3, 2*R + |x 0-y 0| < |x i.succ-y i.succ|

/-- The full algebra is generated by the local field closures. Graded
locality is needed only between an arbitrary local operator and an even one.
The tests for locality are constructed below. -/
structure D3.PhysicalNet (V : Vacuum H) (S : Superalgebra D) (Γ : Module.End ℂ D) where
  grading : H →L[ℂ] H
  grading_on : ∀ v : D, grading v = (Γ v : H)
  invariant : ∀ x, Commute grading (V.U x)
  fields : Spacetime → ℝ → Set (Module.End ℂ D)
  full : Spacetime → ℝ → Subalgebra ℂ (H →L[ℂ] H)
  directed : ∀ x R, 0 < R → ∀ y T, 0 < T →
    ∃ z u, 0 < u ∧ full x R ≤ full z u ∧ full y T ≤ full z u
  covariance : ∀ x R, 0 < R → ∀ B ∈ full x R, ∀ y, V.translate B y ∈ full (x+y) R
  isotony : ∀ x R, 0 < R → ∀ t : ℝ, |t| ≤ R → full (x + timeVec t) R ≤ full x (2*R)
  generation : ∀ x R, 0 < R → ∀ B, B ∈ full x R ↔ Generated (fields x R) B
  cyclicFields : ∀ K : Submodule ℂ H, IsClosed (K : Set H) → V.Ω ∈ K →
    (∀ x R, 0 < R → ∀ F ∈ fields x R, ∀ v : D, (v : H) ∈ K → (F v : H) ∈ K) →
    K = ⊤
  locality_even : ∀ R, 0 < R → ∀ T, 0 < T → ∀ x y : Spacetime,
    (∃ i : Fin 3, R+T+|x 0-y 0| < |x i.succ-y i.succ|) →
    ∀ B ∈ full x R, ∀ A ∈ full y T, Commute grading A → B * A = A * B
  graded : ∀ x R, 0 < R → ∀ F ∈ fields x R, ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧
    F * Γ = σ • (Γ * F) ∧ ∀ z w, realCharge S z w * F - σ • (F * realCharge S z w) ∈ fields x R
  dual : ∀ x R, 0 < R → ∀ F ∈ fields x R, ∃ J : Module.End ℂ D,
    ∀ u v : D, ⟪F u,v⟫_ℂ = ⟪u,J v⟫_ℂ
  affiliated : ∀ x R, 0 < R → ∀ F ∈ fields x R, ∀ B : H →L[ℂ] H,
    (∀ A ∈ full x R, B * A = A * B) → Preserves F B

/-- The tests used inside the locality proof form the commutant of the
even algebra. In particular every bounded remote operator, of either parity,
can be used as a probe of a translated even observable. -/
def D3.PhysicalNet.tests (M : PhysicalNet V S Γ) (x : Spacetime) (R : ℝ) :
    Set (H →L[ℂ] H) :=
  {U | ∀ B ∈ M.full x R, Commute M.grading B → U * B = B * U}

/-- The smaller family used for the graph approximation in D.3.
Each test except the grading reduces the graph of every local smear. -/
def D3.PhysicalNet.probes (M : PhysicalNet V S Γ) (x : Spacetime) (R : ℝ) :
    Set (H →L[ℂ] H) :=
  insert M.grading {U | ∀ F ∈ M.fields x R,
    Preserves F U ∧ Preserves F (ContinuousLinearMap.adjoint U)}

theorem D3.PhysicalNet.probes_iff (M : PhysicalNet V S Γ) (x : Spacetime) {R : ℝ}
    (hr : 0 < R) (B : H →L[ℂ] H) :
    EvenLocal (M.probes x R) B ↔ B ∈ M.full x R ∧ Commute M.grading B := by
  constructor
  · intro h
    exact ⟨(M.generation x R hr B).mpr fun U hu => h U (Or.inr hu), h _ (Or.inl rfl)⟩
  · rintro ⟨h,g⟩ U (rfl|hu)
    · exact g
    · exact (M.generation x R hr B).mp h U hu

theorem D3.PhysicalNet.tests_iff (M : PhysicalNet V S Γ) (x : Spacetime) {R : ℝ}
    (hr : 0 < R) (B : H →L[ℂ] H) :
    EvenLocal (M.tests x R) B ↔ B ∈ M.full x R ∧ Commute M.grading B := by
  constructor
  · intro h
    refine (M.probes_iff x hr B).mp ?_
    rintro U (rfl|hu)
    · exact h _ (fun _ _ g => g.eq)
    · exact h _ (fun A ha _ => (M.generation x R hr A).mp ha U hu)
  · rintro ⟨h,g⟩ U hu
    exact hu _ h g

private theorem adj_prod (U A : H →L[ℂ] H) :
    ContinuousLinearMap.adjoint (U * A) =
      ContinuousLinearMap.adjoint A * ContinuousLinearMap.adjoint U :=
  ContinuousLinearMap.adjoint_comp U A

theorem D3.PhysicalNet.adj (M : PhysicalNet V S Γ) (x : Spacetime) (R : ℝ)
    (hr : 0 < R) (B : H →L[ℂ] H) (hb : B ∈ M.full x R) :
    ContinuousLinearMap.adjoint B ∈ M.full x R := by
  apply (M.generation _ _ hr _).mpr
  intro U hu
  have h := (M.generation x R hr B).mp hb (ContinuousLinearMap.adjoint U) fun F hf =>
    ⟨(hu F hf).2, by rw [ContinuousLinearMap.adjoint_adjoint]; exact (hu F hf).1⟩
  simpa only [adj_prod,ContinuousLinearMap.adjoint_adjoint] using
    congrArg ContinuousLinearMap.adjoint h.eq.symm

theorem D3.PhysicalNet.grading_adj (M : PhysicalNet V S Γ) (g : D3.Sym Γ) :
    ContinuousLinearMap.adjoint M.grading = M.grading := by
  apply ContinuousLinearMap.ext
  intro x
  apply S.dense.eq_of_inner_left
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left,M.grading_on]
  refine (show DenseRange (fun u : D => (u : H)) from denseRange_subtype_val.mpr S.dense).induction_on x
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun u => ?_)
  rw [M.grading_on]
  exact (g u y).symm

theorem D3.PhysicalNet.star (M : PhysicalNet V S Γ) (g : D3.Sym Γ) (x : Spacetime) (R : ℝ)
    (hr : 0 < R) (U : H →L[ℂ] H) (hu : U ∈ M.tests x R) :
    ContinuousLinearMap.adjoint U ∈ M.tests x R := by
  intro A ha ga
  have h : Commute M.grading (ContinuousLinearMap.adjoint A) := by
    simpa only [adj_prod,M.grading_adj g] using congrArg ContinuousLinearMap.adjoint ga.eq.symm
  simpa only [adj_prod,ContinuousLinearMap.adjoint_adjoint] using
    congrArg ContinuousLinearMap.adjoint (hu _ (M.adj _ _ hr _ ha) h).symm

theorem D3.PhysicalNet.translate (M : PhysicalNet V S Γ) (x : Spacetime) (R : ℝ)
    (hr : 0 < R) (B : H →L[ℂ] H) (hb : EvenLocal (M.tests x R) B) (y : Spacetime) :
    EvenLocal (M.tests (x+y) R) (V.translate B y) := by
  obtain ⟨h,g⟩ := (M.tests_iff x hr B).mp hb
  exact (M.tests_iff _ hr _).mpr ⟨M.covariance _ _ hr _ h y,
    ((M.invariant y).mul_right g).mul_right (M.invariant (-y))⟩

theorem D3.PhysicalNet.inner (M : PhysicalNet V S Γ) (x : Spacetime) (R : ℝ)
    (hr : 0 < R) (t : ℝ) (ht : |t| ≤ R) (B : H →L[ℂ] H)
    (hb : EvenLocal (M.tests (x + timeVec t) R) B) :
    EvenLocal (M.tests x (2*R)) B := by
  obtain ⟨h,g⟩ := (M.tests_iff _ hr _).mp hb
  exact (M.tests_iff _ (by positivity) _).mpr ⟨M.isotony _ _ hr t ht h,g⟩

theorem D3.PhysicalNet.even (M : PhysicalNet V S Γ) (x : Spacetime) (R : ℝ)
    (hr : 0 < R) (B : H →L[ℂ] H) (hb : EvenLocal (M.tests x R) B) (A : Module.End ℂ D)
    (ha : ∀ u : D, B u = (A u : H)) : Commute Γ A := by
  have g := ((M.tests_iff _ hr _).mp hb).2
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  have h := DFunLike.congr_fun g.eq (v : H)
  simp only [ContinuousLinearMap.mul_apply, ha, M.grading_on] at h
  exact h

/-- A homogeneous affiliated smear passes the D.3 tests even if it is
absent from the chosen generating family. For an odd smear the input
grading is the negative of the output grading. -/
theorem D3.PhysicalNet.affiliated_probe (M : PhysicalNet V S Γ) (g : D3.Sym Γ)
    {x : Spacetime} {R : ℝ} (hr : 0 < R)
    (hom : ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧ F * Γ = σ • (Γ * F))
    (aff : ∀ B : H →L[ℂ] H, (∀ A ∈ M.full x R, B * A = A * B) → Preserves F B)
    (U : H →L[ℂ] H) (hu : U ∈ M.probes x R) :
    ∃ W : H →L[ℂ] H, ∀ p ∈ closure (Set.range (fun u : D => ((u : H), (F u : H)))),
      (W p.1, U p.2) ∈ closure (Set.range (fun u : D => ((u : H), (F u : H)))) ∧
      (ContinuousLinearMap.adjoint W p.1, ContinuousLinearMap.adjoint U p.2) ∈
        closure (Set.range (fun u : D => ((u : H), (F u : H)))) := by
  rcases hu with rfl|hu
  · obtain ⟨σ,hσ,hg⟩ := hom
    let W := σ • M.grading
    have hw : ContinuousLinearMap.adjoint W = W := by
      unfold W
      rw [map_smulₛₗ,M.grading_adj g]
      rcases hσ with rfl|rfl <;> simp
    have hF (u : D) : F (σ • Γ u) = Γ (F u) := by
      rw [map_smul,show F (Γ u) = σ • Γ (F u) from DFunLike.congr_fun hg u,smul_smul,
        show σ * σ = 1 by rcases hσ with rfl|rfl <;> simp,one_smul]
    let G := (D3.graph F).topologicalClosure
    have hsub : (D3.graph F : Set (H × H)) ⊆
        (fun p : H × H => (W p.1,M.grading p.2)) ⁻¹' (G : Set (H × H)) := by
      rintro _ ⟨u,rfl⟩
      change (W (u : H), M.grading (F u : H)) ∈ G
      unfold W
      rw [ContinuousLinearMap.smul_apply,M.grading_on,M.grading_on,← hF]
      exact (D3.graph F).le_topologicalClosure ⟨σ • Γ u,rfl⟩
    refine ⟨W,fun p hp => ?_⟩
    have h := closure_minimal hsub
      ((Submodule.isClosed_topologicalClosure _).preimage (by fun_prop)) hp
    rw [hw,M.grading_adj g]
    exact ⟨h,h⟩
  · have h := aff U (fun A ha => (M.generation x R hr A).mp ha U hu)
    have k : Preserves F (ContinuousLinearMap.adjoint U) := by
      refine aff _ (fun A ha => (M.generation x R hr A).mp ha _ (fun G hG => ?_))
      rw [ContinuousLinearMap.adjoint_adjoint]
      exact ⟨(hu G hG).2,(hu G hG).1⟩
    exact ⟨U,fun p hp => ⟨h p hp,k p hp⟩⟩

/-- A homogeneous smear passes the graph tests needed in D.3. For an
odd smear the input grading is the negative of the output grading. -/
theorem D3.PhysicalNet.probe_graph (M : PhysicalNet V S Γ) (g : D3.Sym Γ)
    {x : Spacetime} {R : ℝ} (hr : 0 < R) (hf : F ∈ M.fields x R)
    (U : H →L[ℂ] H) (hu : U ∈ M.probes x R) :
    ∃ W : H →L[ℂ] H, ∀ p ∈ closure (Set.range (fun u : D => ((u : H), (F u : H)))),
      (W p.1, U p.2) ∈ closure (Set.range (fun u : D => ((u : H), (F u : H)))) ∧
      (ContinuousLinearMap.adjoint W p.1, ContinuousLinearMap.adjoint U p.2) ∈
        closure (Set.range (fun u : D => ((u : H), (F u : H)))) := by
  obtain ⟨σ,hσ,hg,_⟩ := M.graded x R hr F hf
  exact M.affiliated_probe g hr ⟨σ,hσ,hg⟩ (M.affiliated x R hr F hf) U hu

theorem D3.PhysicalNet.graph_value (M : PhysicalNet V S Γ) {x : Spacetime} {R : ℝ}
    (hr : 0 < R) (hf : F ∈ M.fields x R) {v : D} {w : H}
    (h : ((v : H),w) ∈ (D3.graph F).topologicalClosure) : w = (F v : H) := by
  obtain ⟨J,hj⟩ := M.dual _ _ hr _ hf
  exact graph_unique S.dense hj h ((D3.graph F).le_topologicalClosure ⟨v,rfl⟩)

def D3.PhysicalNet.states (M : PhysicalNet V S Γ) : Submodule ℂ H where
  carrier := {v | ∃ x R, 0 < R ∧ ∃ B ∈ M.full x R, v = B V.Ω}
  zero_mem' := ⟨0,1,one_pos,0,(M.full 0 1).zero_mem,rfl⟩
  add_mem' := by
    rintro _ _ ⟨x,R,hR,B,hB,rfl⟩ ⟨y,T,hT,A,hA,rfl⟩
    obtain ⟨z,u,hu,hx,hy⟩ := M.directed x R hR y T hT
    exact ⟨z,u,hu,B+A,(M.full z u).add_mem (hx hB) (hy hA),rfl⟩
  smul_mem' := by
    rintro c _ ⟨x,R,hR,B,hB,rfl⟩
    exact ⟨x,R,hR,c • B,(M.full x R).smul_mem hB c,rfl⟩

theorem D3.PhysicalNet.state_action (M : PhysicalNet V S Γ) {x : Spacetime} {R : ℝ}
    (hr : 0 < R) (hB : B₀ ∈ M.full x R) (v : H) (hv : v ∈ M.states.topologicalClosure) :
    B₀ v ∈ M.states.topologicalClosure := by
  have h : (M.states : Set H) ⊆ B₀ ⁻¹' (M.states.topologicalClosure : Set H) := by
    rintro _ ⟨y,T,hT,A,hA,rfl⟩
    obtain ⟨z,u,hu,hx,hy⟩ := M.directed x R hr y T hT
    exact M.states.le_topologicalClosure ⟨z,u,hu,B₀*A,(M.full z u).mul_mem (hx hB) (hy hA),rfl⟩
  exact closure_minimal h ((Submodule.isClosed_topologicalClosure _).preimage B₀.continuous) hv

/-- The projection onto bounded local states reduces all local algebras.
Affiliation then propagates field cyclicity through this projection,
including odd states. -/
theorem D3.PhysicalNet.state_dense (M : PhysicalNet V S Γ) : Dense (M.states : Set H) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  let K := M.states.topologicalClosure
  have hK : IsClosed (K : Set H) := Submodule.isClosed_topologicalClosure _
  letI : CompleteSpace K := hK.completeSpace_coe
  let J := K.subtypeL.comp K.orthogonalProjection
  apply M.cyclicFields K hK
  · exact M.states.le_topologicalClosure ⟨0,1,one_pos,1,(M.full 0 1).one_mem,rfl⟩
  intro x R hr F hf v hv
  have comm (A : H →L[ℂ] H) (ha : A ∈ M.full x R) : J * A = A * J := by
    apply ContinuousLinearMap.ext
    intro u
    refine Submodule.eq_orthogonalProjection_of_mem_orthogonal
      (M.state_action hr ha _ (K.orthogonalProjection u).property) ?_
    change A u - A (K.orthogonalProjection u) ∈ K.orthogonal
    rw [← map_sub,Submodule.mem_orthogonal']
    intro z hz
    rw [← ContinuousLinearMap.adjoint_inner_right]
    exact (K.mem_orthogonal' _).mp (K.sub_orthogonalProjection_mem_orthogonal u) _
      (M.state_action hr (M.adj _ _ hr _ ha) z hz)
  have e : J (v : H) = (v : H) := Submodule.orthogonalProjection_eq_self_iff.mpr hv
  have h := M.affiliated x R hr F hf J comm ((v : H),(F v : H))
    ((D3.graph F).le_topologicalClosure ⟨v,rfl⟩)
  dsimp only at h
  rw [e] at h
  exact Submodule.orthogonalProjection_eq_self_iff.mp (M.graph_value hr hf h)

theorem D3.PhysicalNet.cyclic (M : PhysicalNet V S Γ) (R : ℝ) (hR : 0 < R) :
    Dense {v : H | ∃ B : H →L[ℂ] H, v = B V.Ω ∧ ∃ L : ℝ,
      ∀ x : Spacetime, L + |x 0| ≤ x 1 → B ∈ M.tests x R} := by
  apply M.state_dense.mono
  rintro _ ⟨y,T,hT,B,hB,rfl⟩
  refine ⟨B,rfl,T+R+|y 0|+y 1+1,fun x hx => M.locality_even T hT R hR y x ?_ B hB⟩
  refine ⟨0,?_⟩
  change T+R+|y 0-x 0| < |y 1-x 1|
  linarith [abs_sub (y 0) (x 0),neg_le_abs (y 1-x 1)]

theorem D3.PhysicalNet.locality (M : PhysicalNet V S Γ) (R : ℝ) (hr : 0 < R)
    (x y : Spacetime) (h : SpatiallyDisjoint R x y)
    (B : H →L[ℂ] H) (hb : EvenLocal (M.tests x R) B) :
    B ∈ M.tests y R ∧ ∀ F ∈ M.fields y R, Preserves F B := by
  obtain ⟨i,hi⟩ := h
  refine ⟨M.locality_even R hr R hr x y ⟨i,by linarith⟩ B (((M.tests_iff _ hr _).mp hb).1),
    fun F hf => M.affiliated _ _ hr _ hf _ ?_⟩
  intro A ha
  apply Eq.symm
  refine hb A (M.locality_even R hr R hr y x ⟨i,?_⟩ A ha)
  rw [abs_sub_comm (y 0),abs_sub_comm (y i.succ)]
  linarith

omit [CompleteSpace H] in
theorem D3.disjoint_dilate {r : ℝ} (hr : 0 < r) (a : Spacetime)
    {x y : Spacetime} (h : Separated x y) :
    SpatiallyDisjoint (2*r) (a + r • x) (a + r • y) := by
  obtain ⟨i,hi⟩ := h
  refine ⟨i,?_⟩
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_sub_add_left_eq_sub,← mul_sub,
    abs_mul,abs_of_pos hr]
  linarith [mul_lt_mul_of_pos_left hi hr]

omit [CompleteSpace H] in
theorem D3.charge_coefficients {r : ℝ} (hr : 0 < r) (z w : ℂ) (S : Superalgebra D) :
    realCharge (rescale S hr) z w =
      realCharge S ((Real.sqrt r : ℂ)*z) ((Real.sqrt r : ℂ)*w) := by
  rw [rescale_charge]
  simp only [realCharge,map_mul,Complex.conj_ofReal]
  module

/-- Restrict one net to the regions needed by the proof in the new units. -/
def D3.PhysicalNet.atRadius (M : PhysicalNet V S Γ) (m : Units V S P Γ)
    (core : SmoothDomain (weight S)) (a : Spacetime) {r : ℝ} (hr : 0 < r) :
    Net (dilate V hr) (rescale S hr) Γ where
  innerTests := M.tests a r
  outerTests x := M.tests (a+r • x) (2*r)
  fields x := M.fields (a+r • x) (2*r)
  star := M.star m.parity.symm a r hr
  inclusion B hb t ht := by
    rw [smul_zero,add_zero]
    have h : |r*t| ≤ r := by
      rw [abs_mul,abs_of_pos hr]
      rw [Real.norm_eq_abs] at ht
      exact mul_le_of_le_one_right hr.le (by linarith)
    apply M.inner a r hr _ h
    have he : (dilate V hr).translate B (timeVec t) = V.translate B (timeVec (r*t)) := by
      simp only [dilate,Vacuum.translate,smul_neg,timeVec,smul_smul]
    rw [he]
    exact M.translate a r hr B hb _
  translate B hb x := by
    rw [smul_zero,add_zero] at hb
    have he : (dilate V hr).translate B x = V.translate B (r • x) := by
      simp only [dilate,Vacuum.translate,smul_neg]
    rw [he]
    exact M.translate a (2*r) (by positivity) B hb _
  even x := M.even _ _ (by positivity)
  generate x B hb := (M.generation _ _ (by positivity) B).mp
    ((M.tests_iff _ (by positivity) _).mp hb).1
  cyclic := by
    apply (M.cyclic (2*r) (by positivity)).mono
    rintro _ ⟨B,rfl,L,hB⟩
    refine ⟨B,rfl,(L+|a 0|-a 1)/r,fun x hx => hB _ ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have he : L+|a 0|-a 1 ≤ (x 1 - |x 0|)*r :=
      (div_le_iff₀ hr).mp (le_sub_iff_add_le.mpr hx)
    have ht := abs_add_le (a 0) (r * x 0)
    rw [abs_mul,abs_of_pos hr] at ht
    linarith
  localize x y h B hb := (M.locality _ (by positivity) _ _ (disjoint_dilate hr a h) B hb).1
  energy x F hf := by
    obtain ⟨J,hj⟩ := M.dual _ _ (by positivity) F hf
    exact field_growth (m.rescaled hr).scale (core.rescale hr) hj
  graded x F hf := by
    obtain ⟨σ,hσ,sg,v⟩ := M.graded _ _ (by positivity) F hf
    refine ⟨σ,hσ,sg,fun z w => ?_⟩
    rw [charge_coefficients]
    exact v _ _
  closed x F hf v w hw := Subtype.ext (M.graph_value (by positivity) hf hw)
  affiliated x y h B hb :=
    (M.locality _ (by positivity) _ _ (disjoint_dilate hr a h) B hb).2

/-- Uniform estimate, positive energies. All local algebras, charges,
translations and projections come from the same physical data. -/
theorem D3.positive_measurement (m : Units V S P Γ) (core : EnergyDomain S m.cut)
    (M : PhysicalNet V S Γ) (a : Spacetime) {E r : ℝ} (he : 0 < E) (hr : 0 < r)
    (band : E*r ≤ 1) {B : H →L[ℂ] H} (localB : B ∈ M.full a r)
    (evenB : Commute M.grading B)
    (hn : ‖B‖ ≤ 1) :
    ‖P E * (B - ⟪V.Ω,B V.Ω⟫_ℂ • (1 : H →L[ℂ] H)) * P E‖ ≤ measurementCost * (E*r) := by
  have h := unit_measurement (m.rescaled hr) ((m.smooth_domain core).rescale hr)
    (M.atRadius m (m.smooth_domain core) a hr) ((M.tests_iff _ hr B).mpr ⟨localB,evenB⟩)
    hn (mul_pos he hr) band
  simp only [compression,scaledCut,mul_div_cancel_right₀ _ hr.ne'] at h
  exact h

omit [CompleteSpace H] in
theorem D3.zero_compress (p : EnergyCut (S.P 0) P) {E : ℝ} (he : 0 < E)
    (A : H →L[ℂ] H) : ‖P 0 * A * P 0‖ ≤ ‖P E * A * P E‖ := by
  have h (x : H) : P E (P 0 x) = P 0 x := by
    let u := p.core (E := 0) le_rfl x
    have h0 := p.low 0 le_rfl u (p.core_fixed le_rfl x)
    rw [zero_mul] at h0
    have hz := norm_le_zero_iff.mp h0
    have h1 := p.high E he.le u
    rw [hz,Submodule.coe_zero,map_zero,sub_zero,norm_zero] at h1
    exact (sub_eq_zero.mp (norm_le_zero_iff.mp
      (le_of_mul_le_mul_left (by simpa only [mul_zero] using h1) he))).symm
  have hl : P E * P 0 = P 0 := ContinuousLinearMap.ext h
  have hr : P 0 * P E = P 0 := by
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_left ℂ
    intro y
    rw [ContinuousLinearMap.mul_apply,← p.hermitian 0 le_rfl,← p.hermitian E he.le,
      h,p.hermitian 0 le_rfl]
  have hu := block_norm _ (P E * A * P E) _ (p.contract 0 le_rfl) (p.contract 0 le_rfl)
  rwa [← mul_assoc,← mul_assoc,hr,mul_assoc,hl] at hu

/-- Xu D.2, including the endpoint E = 0. No limiting statement is
assumed on the local algebras or their spectral projections. -/
theorem D3.small_region (m : Units V S P Γ) (core : EnergyDomain S m.cut)
    (M : PhysicalNet V S Γ) (a : Spacetime) {E r : ℝ} (he : 0 ≤ E) (hr : 0 < r)
    (band : E*r ≤ 1) {B : H →L[ℂ] H} (localB : B ∈ M.full a r)
    (evenB : Commute M.grading B)
    (hn : ‖B‖ ≤ 1) :
    ‖P E * (B - ⟪V.Ω,B V.Ω⟫_ℂ • (1 : H →L[ℂ] H)) * P E‖ ≤ measurementCost * (E*r) := by
  rcases he.eq_or_lt with h | h
  · subst E
    have t : Tendsto (fun s : ℝ => measurementCost * (s*r)) (𝓝[>] 0)
        (𝓝 (measurementCost * (0*r))) :=
      ((show Continuous (fun s : ℝ => measurementCost * (s*r)) by fun_prop).tendsto 0).mono_left
        nhdsWithin_le_nhds
    apply ge_of_tendsto t
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (show (0:ℝ) < 1/r by positivity))]
      with s hs ht
    have hs' : 0 < s := hs
    have ht' : s < 1/r := ht
    exact (zero_compress m.cut hs' _).trans
      (positive_measurement m core M a hs' hr ((lt_div_iff₀ hr).mp ht').le localB evenB hn)
  · exact positive_measurement m core M a h hr band localB evenB hn

/-- The same estimate with the domain given by the iterated closed graph. -/
theorem D3.small_region_from_graph (m : Units V S P Γ)
    (domain : ∀ v : H, v ∈ D ↔ AllPowers (weight S) v)
    (M : PhysicalNet V S Γ) (a : Spacetime) {E r : ℝ} (he : 0 ≤ E) (hr : 0 < r)
    (band : E*r ≤ 1) {B : H →L[ℂ] H} (localB : B ∈ M.full a r)
    (evenB : Commute M.grading B)
    (hn : ‖B‖ ≤ 1) :
    ‖P E * (B - ⟪V.Ω,B V.Ω⟫_ℂ • (1 : H →L[ℂ] H)) * P E‖ ≤ measurementCost * (E*r) :=
  small_region m (m.domain_iff.mpr domain) M a he hr band localB evenB hn

/-- The projection estimate used in D.3, valid on every admissible band. -/
theorem D3.projection_measurement (m : Units V S P Γ) (core : EnergyDomain S m.cut)
    (M : PhysicalNet V S Γ) (a : Spacetime) {E r : ℝ} (he : 0 ≤ E) (hr : 0 < r)
    (band : E*r ≤ 1) :
    ∀ L : H →L[ℂ] H, EvenLocal (M.probes a r) L → ContinuousLinearMap.adjoint L = L →
      L * L = L → ‖L‖ ≤ 1 →
      ‖P E * (L - ⟪V.Ω,L V.Ω⟫_ℂ • (1 : H →L[ℂ] H)) * P E‖ ≤ measurementCost * (E*r) :=
  fun L hl _ _ hn => small_region m core M a he hr band
    ((M.probes_iff a hr L).mp hl).1 ((M.probes_iff a hr L).mp hl).2 hn

/-- In D.3 the radius and even local projection can depend on the energy.
The center is allowed to depend on the radius as well. -/
theorem D3.lift_measurement (m : Units V S P Γ) (core : EnergyDomain S m.cut)
    (M : PhysicalNet V S Γ) (a : ℝ → Spacetime) :
    ∀ᶠ E in 𝓝[>] (0 : ℝ), ∀ r : ℝ, 0 < r → E*r ≤ 1 →
      ∀ L : H →L[ℂ] H, EvenLocal (M.probes (a r) r) L → ContinuousLinearMap.adjoint L = L →
        L * L = L → ‖L‖ ≤ 1 →
        ‖P E * (L - ⟪V.Ω,L V.Ω⟫_ℂ • (1 : H →L[ℂ] H)) * P E‖ ≤ measurementCost * (E*r) := by
  filter_upwards [self_mem_nhdsWithin] with E he
  exact fun r hr band =>
    projection_measurement m core M (a r) (show 0 < E from he).le hr band

/-- Vanishing is uniform for varying centers, observables and radii. No
convergence of any individual datum is needed apart from the product Er. -/
theorem D3.shrinking_measurements (m : Units V S P Γ) (core : EnergyDomain S m.cut)
    (M : PhysicalNet V S Γ) {ι : Type*} {l : Filter ι} {E r : ι → ℝ}
    (a : ι → Spacetime) (B : ι → H →L[ℂ] H)
    (small : Tendsto (fun i => E i * r i) l (𝓝 0))
    (h : ∀ᶠ i in l, 0 ≤ E i ∧ 0 < r i ∧ B i ∈ M.full (a i) (r i) ∧
      Commute M.grading (B i) ∧ ‖B i‖ ≤ 1) :
    Tendsto (fun i => P (E i) * (B i - ⟪V.Ω,B i V.Ω⟫_ℂ • (1 : H →L[ℂ] H)) * P (E i))
      l (𝓝 0) := by
  have k := small.const_mul measurementCost
  rw [mul_zero] at k
  refine squeeze_zero_norm' ?_ k
  filter_upwards [h,small.eventually (gt_mem_nhds zero_lt_one)] with i hi he
  exact small_region m core M (a i) hi.1 hi.2.1 (le_of_lt he)
    hi.2.2.1 hi.2.2.2.1 hi.2.2.2.2

/-- At the short-test radius bη/E the bound is uniform in every positive
energy. Its right-hand side tends to zero with η. -/
theorem D3.short_radius (m : Units V S P Γ) (core : EnergyDomain S m.cut)
    (M : PhysicalNet V S Γ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ E : ℝ, 0 < E → ∀ a : Spacetime,
      ∀ L : H →L[ℂ] H, EvenLocal (M.probes a (b*η/E)) L → ‖L‖ ≤ 1 →
        ‖P E * (L - ⟪V.Ω,L V.Ω⟫_ℂ • (1 : H →L[ℂ] H)) * P E‖ ≤ measurementCost * b * η := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (show (0:ℝ) < 1/b by positivity))] with η hη hu
  change 0 < η at hη
  change η < 1/b at hu
  intro E he a L hl hn
  have hr : 0 < b*η/E := by positivity
  have eq : E * (b*η/E) = b*η := by field_simp
  have band : E * (b*η/E) ≤ 1 := by
    rw [eq,mul_comm]
    exact ((lt_div_iff₀ hb).mp hu).le
  obtain ⟨h,e⟩ := (M.probes_iff _ hr L).mp hl
  simpa only [eq,mul_assoc] using small_region m core M a he.le hr band h e hn

/-! ## Declaration audit

Every named public declaration has its own audit. The release checks
the non-theorem messages against their exact expected text so that
the theorem stream matches the pinned project checker. All messages
are also recorded in a separate run of the unguarded audit. -/

#print axioms XuGap.D3.Scale.powers
#print axioms XuGap.D3.Regular.next
#print axioms XuGap.D3.Regular.commutator
#print axioms XuGap.D3.Regular.growth
#print axioms XuGap.D3.shift_apply
#print axioms XuGap.D3.Skew.real
#print axioms XuGap.D3.Skew.lower
#print axioms XuGap.D3.dense_shift
#print axioms XuGap.D3.inverse_exists
#print axioms XuGap.D3.Inverse.identity
#print axioms XuGap.D3.Inverse.pair
#print axioms XuGap.D3.Inverse.injective
#print axioms XuGap.D3.graph_density
#print axioms XuGap.D3.Inverse.graph
#print axioms XuGap.D3.Inverse.transport
#print axioms XuGap.D3.Inverse.preserves
#print axioms XuGap.D3.Skew.neg
#print axioms XuGap.D3.Regular.neg
#print axioms XuGap.D3.commute_generated
#print axioms XuGap.D3.Parity.isometry
#print axioms XuGap.D3.skew_bracket
#print axioms XuGap.D3.twist_skew
#print axioms XuGap.D3.twist_time
#print axioms XuGap.D3.variation_cost
#print axioms XuGap.D3.twist_regular
#print axioms XuGap.D3.Remote.commute
#print axioms XuGap.D3.first_locality
#print axioms XuGap.D3.second_locality
#print axioms XuGap.D3.derivative_local
#print axioms XuGap.D3.odd_sum
#print axioms XuGap.D3.weight_expand
#print axioms XuGap.D3.weight_sym
#print axioms XuGap.D3.weight_reduce
#print axioms XuGap.D3.power_reduce
#print axioms XuGap.D3.weight_dense
#print axioms XuGap.D3.charge_sym
#print axioms XuGap.D3.charge_time
#print axioms XuGap.D3.charge_from_components
#print axioms XuGap.D3.charge_scale
#print axioms XuGap.D3.charge_band
#print axioms XuGap.D3.charge_square
#print axioms XuGap.D3.null_frame
#print axioms XuGap.D3.frame_bound
#print axioms XuGap.D3.cube_card
#print axioms XuGap.D3.radius
#print axioms XuGap.D3.offsets_apart
#print axioms XuGap.D3.mean_const
#print axioms XuGap.D3.mean_sub
#print axioms XuGap.D3.mean_bound
#print axioms XuGap.D3.grid_zero
#print axioms XuGap.D3.grid_swap
#print axioms XuGap.D3.grid_error
#print axioms XuGap.D3.grid_step
#print axioms XuGap.D3.grid_tail
#print axioms XuGap.D3.grid_oscillation
#print axioms XuGap.D3.choose_level
#print axioms XuGap.D3.oscillation
#print axioms XuGap.D3.Vacuum.orthogonal
#print axioms XuGap.D3.Vacuum.orbit_zero
#print axioms XuGap.D3.Vacuum.shift_far
#print axioms XuGap.D3.Vacuum.bound_far
#print axioms XuGap.D3.matrix_norm
#print axioms XuGap.D3.matrix_vector
#print axioms XuGap.D3.Units.vector_derivative
#print axioms XuGap.D3.Units.vectors
#print axioms XuGap.D3.Units.diff
#print axioms XuGap.D3.Units.ward
#print axioms XuGap.D3.momentum_sym
#print axioms XuGap.D3.momentum_coord
#print axioms XuGap.D3.cut_limit
#print axioms XuGap.D3.cut_total
#print axioms XuGap.D3.Units.move
#print axioms XuGap.D3.Units.symm
#print axioms XuGap.D3.Units.band
#print axioms XuGap.D3.coordinate_cone
#print axioms XuGap.D3.Units.fixed_momentum
#print axioms XuGap.D3.Units.spectral
#print axioms XuGap.D3.Units.reduces
#print axioms XuGap.D3.Units.vacuum_mem
#print axioms XuGap.D3.Units.vacuum_momentum
#print axioms XuGap.D3.Units.vacuum_cut
#print axioms XuGap.D3.Units.vacuum_charges
#print axioms XuGap.D3.Units.scale
#print axioms XuGap.D3.Units.local_derivative
#print axioms XuGap.D3.Vacuum.translation_sub
#print axioms XuGap.D3.Units.block
#print axioms XuGap.D3.difference_of_derivative
#print axioms XuGap.D3.Units.difference
#print axioms XuGap.D3.Smoothed.anticommute
#print axioms XuGap.D3.cost_nonneg
#print axioms XuGap.D3.Smoothed.first_sum
#print axioms XuGap.D3.double_bracket
#print axioms XuGap.D3.Smoothed.second_sum
#print axioms XuGap.D3.grid_derivative
#print axioms XuGap.D3.Smoothed.grid_difference
#print axioms XuGap.D3.Vacuum.cyclic_center
#print axioms XuGap.D3.smooth_bound
#print axioms XuGap.D3.jet_smooth
#print axioms XuGap.D3.jet_support
#print axioms XuGap.D3.prices_nonneg
#print axioms XuGap.D3.profile_mass
#print axioms XuGap.D3.prices_zero
#print axioms XuGap.D3.Vacuum.cont
#print axioms XuGap.D3.integrand_int
#print axioms XuGap.D3.average_at
#print axioms XuGap.D3.average_sym
#print axioms XuGap.D3.average_expect
#print axioms XuGap.D3.pair_bound
#print axioms XuGap.D3.Units.pair_step
#print axioms XuGap.D3.Units.pair_powers
#print axioms XuGap.D3.Units.average_domain
#print axioms XuGap.D3.Units.jets
#print axioms XuGap.D3.Units.smoothCost
#print axioms XuGap.D3.Apart.neighborhood
#print axioms XuGap.D3.short_support
#print axioms XuGap.D3.Net.average_mem
#print axioms XuGap.D3.Net.locality
#print axioms XuGap.D3.Net.smoothed
#print axioms XuGap.D3.average_center
#print axioms XuGap.D3.remove_average
#print axioms XuGap.D3.hermitian_small
#print axioms XuGap.D3.parts
#print axioms XuGap.D3.Net.parts_local
#print axioms XuGap.D3.measurementCost_pos
#print axioms XuGap.D3.measurementCost_nonneg
#print axioms XuGap.D3.unit_measurement
#print axioms XuGap.D3.scaled_norm
#print axioms XuGap.D3.cut_rescale
#print axioms XuGap.D3.rescale_charge
#print axioms XuGap.D3.rescale_momentum
#print axioms XuGap.D3.Units.rescaled
#print axioms XuGap.D3.Units.energy_iff
#print axioms XuGap.D3.Sym.power
#print axioms XuGap.D3.Units.smooth_domain
#print axioms XuGap.D3.graph_unique
#print axioms XuGap.D3.Units.preserves_core
#print axioms XuGap.D3.cut_nested
#print axioms XuGap.D3.Units.all_powers
#print axioms XuGap.D3.Units.domain_iff
#print axioms XuGap.D3.SmoothDomain.change_weight
#print axioms XuGap.D3.SmoothDomain.rescale
#print axioms XuGap.D3.field_growth
#print axioms XuGap.D3.PhysicalNet.probes_iff
#print axioms XuGap.D3.PhysicalNet.tests_iff
#print axioms XuGap.D3.PhysicalNet.adj
#print axioms XuGap.D3.PhysicalNet.grading_adj
#print axioms XuGap.D3.PhysicalNet.star
#print axioms XuGap.D3.PhysicalNet.translate
#print axioms XuGap.D3.PhysicalNet.inner
#print axioms XuGap.D3.PhysicalNet.even
#print axioms XuGap.D3.PhysicalNet.affiliated_probe
#print axioms XuGap.D3.PhysicalNet.probe_graph
#print axioms XuGap.D3.PhysicalNet.graph_value
#print axioms XuGap.D3.PhysicalNet.state_action
#print axioms XuGap.D3.PhysicalNet.state_dense
#print axioms XuGap.D3.PhysicalNet.cyclic
#print axioms XuGap.D3.PhysicalNet.locality
#print axioms XuGap.D3.disjoint_dilate
#print axioms XuGap.D3.charge_coefficients
#print axioms XuGap.D3.positive_measurement
#print axioms XuGap.D3.zero_compress
#print axioms XuGap.D3.small_region
#print axioms XuGap.D3.small_region_from_graph
#print axioms XuGap.D3.projection_measurement
#print axioms XuGap.D3.lift_measurement
#print axioms XuGap.D3.shrinking_measurements
#print axioms XuGap.D3.short_radius

/-- info: 'XuGap.D3.Scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XuGap.D3.Scale
/-- info: 'XuGap.D3.bracket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XuGap.D3.bracket
/-- info: 'XuGap.D3.Regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XuGap.D3.Regular
/-- info: 'XuGap.D3.Skew' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XuGap.D3.Skew
/-- info: 'XuGap.D3.shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XuGap.D3.shift
/-- info: 'XuGap.D3.WeightedDense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XuGap.D3.WeightedDense
/-- info: 'XuGap.D3.Inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XuGap.D3.Inverse
/-- info: 'XuGap.D3.graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XuGap.D3.graph
/-- info: 'XuGap.D3.FieldsBounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XuGap.D3.FieldsBounded
/-- info: 'XuGap.D3.Preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XuGap.D3.Preserves
/-- info: 'XuGap.D3.Generated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XuGap.D3.Generated
/-- info: 'XuGap.D3.Sym' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XuGap.D3.Sym
/-- info: 'XuGap.D3.Parity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XuGap.D3.Parity
/-- info: 'XuGap.D3.twist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XuGap.D3.twist
/-- info: 'XuGap.D3.SmoothCost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XuGap.D3.SmoothCost
/-- info: 'XuGap.D3.cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XuGap.D3.cost
/-- info: 'XuGap.D3.Remote' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XuGap.D3.Remote
/-- info: 'XuGap.D3.weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XuGap.D3.weight
/-- info: 'XuGap.D3.realCharge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XuGap.D3.realCharge
/-- info: 'XuGap.D3.coord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XuGap.D3.coord
/-- info: 'XuGap.D3.momentum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XuGap.D3.momentum
/-- info: 'XuGap.D3.NullRay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XuGap.D3.NullRay
/-- info: 'XuGap.D3.Cube' depends on axioms: [propext] -/
#guard_msgs in
#print axioms XuGap.D3.Cube
/-- info: 'XuGap.D3.cube_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XuGap.D3.cube_nonempty
/-- info: 'XuGap.D3.offset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XuGap.D3.offset
/-- info: 'XuGap.D3.Apart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XuGap.D3.Apart
/-- info: 'XuGap.D3.mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XuGap.D3.mean
/-- info: 'XuGap.D3.grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XuGap.D3.grid
/-- info: 'XuGap.D3.Difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XuGap.D3.Difference
/-- info: 'XuGap.D3.gridCost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XuGap.D3.gridCost
/-- info: 'XuGap.D3.Vacuum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XuGap.D3.Vacuum
/-- info: 'XuGap.D3.Vacuum.expect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XuGap.D3.Vacuum.expect
/-- info: 'XuGap.D3.Vacuum.center' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XuGap.D3.Vacuum.center
/-- info: 'XuGap.D3.Vacuum.translate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XuGap.D3.Vacuum.translate
/-- info: 'XuGap.D3.east' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XuGap.D3.east
/-- info: 'XuGap.D3.CyclicFar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XuGap.D3.CyclicFar
/-- info: 'XuGap.D3.matrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XuGap.D3.matrix
/-- info: 'XuGap.D3.vector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XuGap.D3.vector
/-- info: 'XuGap.D3.Units' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XuGap.D3.Units
/-- info: 'XuGap.D3.Units.vacuum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XuGap.D3.Units.vacuum
/-- info: 'XuGap.D3.compression' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XuGap.D3.compression
/-- info: 'XuGap.D3.Local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XuGap.D3.Local
/-- info: 'XuGap.D3.Smoothed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XuGap.D3.Smoothed
/-- info: 'XuGap.D3.smoothConstant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XuGap.D3.smoothConstant
/-- info: 'XuGap.D3.bump' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XuGap.D3.bump
/-- info: 'XuGap.D3.jet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XuGap.D3.jet
/-- info: 'XuGap.D3.profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XuGap.D3.profile
/-- info: 'XuGap.D3.prices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XuGap.D3.prices
/-- info: 'XuGap.D3.timeVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XuGap.D3.timeVec
/-- info: 'XuGap.D3.integrand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XuGap.D3.integrand
/-- info: 'XuGap.D3.average' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XuGap.D3.average
/-- info: 'XuGap.D3.pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XuGap.D3.pair
/-- info: 'XuGap.D3.SmoothDomain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XuGap.D3.SmoothDomain
/-- info: 'XuGap.D3.Units.onDomain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XuGap.D3.Units.onDomain
/-- info: 'XuGap.D3.EvenLocal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XuGap.D3.EvenLocal
/-- info: 'XuGap.D3.Separated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XuGap.D3.Separated
/-- info: 'XuGap.D3.Net' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XuGap.D3.Net
/-- info: 'XuGap.D3.hermitianCost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XuGap.D3.hermitianCost
/-- info: 'XuGap.D3.realPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XuGap.D3.realPart
/-- info: 'XuGap.D3.imagPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XuGap.D3.imagPart
/-- info: 'XuGap.D3.measurementCost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XuGap.D3.measurementCost
/-- info: 'XuGap.D3.dilate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XuGap.D3.dilate
/-- info: 'XuGap.D3.rescale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XuGap.D3.rescale
/-- info: 'XuGap.D3.scaledCut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XuGap.D3.scaledCut
/-- info: 'XuGap.D3.EnergyDomain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XuGap.D3.EnergyDomain
/-- info: 'XuGap.D3.AllPowers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XuGap.D3.AllPowers
/-- info: 'XuGap.D3.SpatiallyDisjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XuGap.D3.SpatiallyDisjoint
/-- info: 'XuGap.D3.PhysicalNet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XuGap.D3.PhysicalNet
/-- info: 'XuGap.D3.PhysicalNet.tests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XuGap.D3.PhysicalNet.tests
/-- info: 'XuGap.D3.PhysicalNet.probes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XuGap.D3.PhysicalNet.probes
/-- info: 'XuGap.D3.PhysicalNet.states' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XuGap.D3.PhysicalNet.states
/-- info: 'XuGap.D3.PhysicalNet.atRadius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XuGap.D3.PhysicalNet.atRadius

end XuGap
