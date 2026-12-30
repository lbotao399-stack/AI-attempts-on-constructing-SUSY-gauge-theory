import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Exact original #1766 source body: FilledBasic.lean -/

/-!
# Prices of marked entries

A price is charged once at a root. The same set of labels may
have many entries, many supports or many choices of flags. There
is no implicit division by the number of cells or by a factorial.
-/

noncomputable section
open Real
namespace XuGap.Filled

structure Entry (Λ : Type) where
  labels : Finset Λ
  cover : ℕ
  cost : ℝ
  nonneg : 0 ≤ cost

variable {Λ : Type}

/-- Support weight and one radius for each *distinct original label*. -/
def price (r a : ℝ) (x : Entry Λ) : ℝ :=
  r ^ x.labels.card * exp (a * x.cover) * x.cost

theorem price_nonneg {r : ℝ} (hr : 0 ≤ r) (a : ℝ) (x : Entry Λ) :
    0 ≤ price r a x :=
  mul_nonneg (mul_nonneg (pow_nonneg hr _) (exp_pos _).le) x.nonneg

theorem price_mono {r s a b : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (hab : a ≤ b)
    (x : Entry Λ) : price r a x ≤ price s b x := by
  apply mul_le_mul_of_nonneg_right _ x.nonneg
  exact mul_le_mul (pow_le_pow_left₀ hr hrs _) (exp_le_exp.mpr <|
    mul_le_mul_of_nonneg_right hab (Nat.cast_nonneg _)) (exp_pos _).le
      (pow_nonneg (hr.trans hrs) _)

/-- A uniform estimate for an arbitrary finite set of attained orders. -/
theorem finite_geom (s : Finset ℕ) {z : ℝ} (hz : 0 ≤ z) (h : z < 1) :
    ∑ n ∈ s, z ^ n ≤ (1 - z)⁻¹ := by
  have H := hasSum_geometric_of_abs_lt_one (by rwa [abs_of_nonneg hz] : |z| < 1)
  exact H.summable.sum_le_tsum s (fun n _ => pow_nonneg hz n) |>.trans_eq H.tsum_eq

theorem finite_decay (s : Finset ℕ) {b : ℝ} (hb : 0 < b) :
    ∑ n ∈ s, exp (-b * n) ≤ (1 - exp (-b))⁻¹ := by
  simp_rw [mul_comm (-b), Real.exp_nat_mul]
  exact finite_geom s (exp_pos _).le (exp_lt_one_iff.mpr (neg_lt_zero.mpr hb))

/-- The one spare unit of cover exponent absorbs a four-dimensional
count of cells. The displayed numerical constant is deliberately loose. -/
theorem shell_cost {x : ℝ} (hx : 0 ≤ x) :
    (1 + x) ^ 4 * exp (-x) ≤ 8 ^ 4 * exp (-(1/2) * x) := by
  have h : 1 + x ≤ 8 * exp (x/8) := by linarith [add_one_le_exp (x/8)]
  calc
    _ ≤ (8 * exp (x/8)) ^ 4 * exp (-x) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) h _) (exp_pos _).le
    _ = _ := by rw [mul_pow, mul_assoc, ← exp_nat_mul, ← exp_add]; norm_num; ring_nf

#print axioms XuGap.Filled.Entry
#print axioms XuGap.Filled.price
#print axioms XuGap.Filled.price_nonneg
#print axioms XuGap.Filled.price_mono
#print axioms XuGap.Filled.finite_geom
#print axioms XuGap.Filled.finite_decay
#print axioms XuGap.Filled.shell_cost

end XuGap.Filled
/- Exact original #1766 source body: FilledRadius.lean -/

/-!
# Trading the single-group dimension for a uniform price

Use logarithms for the change of scale. In Limits (2) take
t = log M₀,ₗ, H = κ_* t and a = 2 δ t.
-/

noncomputable section
open Real
namespace XuGap.Filled

theorem dimension {Δ δ t k w : ℝ}
    (ht : 0 ≤ t) (hδ : 0 ≤ δ) (hk : 0 ≤ k)
    (hw : w ≤ Δ * k - 4 * (k - 1)) :
    (w - 4 + (2*k - 1) * δ) * t ≤
      k * ((max (Δ - 4) 0 + 4*δ) * t - 2*δ*t) := by
  rw [show k * ((max (Δ - 4) 0 + 4*δ) * t - 2*δ*t) =
      (k * max (Δ - 4) 0 + 2*k*δ) * t by ring]
  apply mul_le_mul_of_nonneg_right _ ht
  linarith [mul_le_mul_of_nonneg_left (le_max_left (Δ-4) (0 : ℝ)) hk]

theorem local_radius {r ρ H a : ℝ} {k : ℕ}
    (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (ha : 0 ≤ a)
    (hr' : r ≤ ρ * exp (-H)) (hk : 1 ≤ k) :
    r ^ k * exp (k * (H - a)) ≤ ρ * exp (-a) := by
  have h : 0 ≤ ρ * exp (-a) := mul_nonneg hρ (exp_pos _).le
  calc
    _ ≤ (ρ * exp (-H)) ^ k * exp (k * (H - a)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr hr' _) (exp_pos _).le
    _ = (ρ * exp (-a)) ^ k := by
      rw [exp_nat_mul, ← mul_pow, mul_assoc, ← exp_add, show -H + (H - a) = -a by ring]
    _ ≤ (ρ * exp (-a)) ^ 1 := pow_le_pow_of_le_one h
      (mul_le_one₀ hρ' (exp_pos _).le (exp_le_one_iff.mpr <| neg_nonpos.mpr ha)) hk
    _ = _ := pow_one _

variable {Λ ι : Type}

/-- Cover three is the input. Only cover two is charged at the output. -/
theorem same_price (s : Finset ι) (x : ι → Entry Λ) (I : Finset Λ) (n : ℕ)
    {r ρ H a C : ℝ} (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (ha : 0 ≤ a)
    (hr' : r ≤ ρ * exp (-H)) (hC : 0 ≤ C)
    (hI : I.Nonempty) (he : ∀ i ∈ s, (x i).labels = I ∧ (x i).cover = n)
    (hc : ∑ i ∈ s, price 1 3 (x i) ≤ C * exp (I.card * (H - a))) :
    ∑ i ∈ s, price r 2 (x i) ≤ C * (ρ * exp (-a)) * exp (-(n : ℝ)) := by
  have h := local_radius hr hρ hρ' ha hr' (Finset.card_pos.mpr hI)
  calc
    _ = r ^ I.card * exp (-(n : ℝ)) * ∑ i ∈ s, price 1 3 (x i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rcases he i hi with ⟨h₁, h₂⟩
      unfold price
      rw [h₁, h₂, one_pow, one_mul, ← mul_assoc, mul_assoc (r ^ I.card) (exp (-(n:ℝ))),
        ← exp_add, show -(n : ℝ) + 3 * n = 2 * n by ring]
    _ ≤ r ^ I.card * exp (-(n : ℝ)) * (C * exp (I.card * (H - a))) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ = C * (r ^ I.card * exp (I.card * (H - a))) * exp (-(n : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hC) (exp_pos _).le

#print axioms XuGap.Filled.dimension
#print axioms XuGap.Filled.local_radius
#print axioms XuGap.Filled.same_price

end XuGap.Filled
/- Exact original #1766 source body: FilledFibres.lean -/

/-!
# Two elementary ways to sum rooted estimates

The index type itself can be infinite. All the estimates hold
for any finite family retained in the expansion.
-/

noncomputable section
open Real
namespace XuGap.Filled

variable {ι J : Type}

theorem sum_fibres [DecidableEq J] (s : Finset ι) (u : ι → J) (f : ι → ℝ)
    (b : J → ℝ) (h : ∀ j ∈ s.image u, ∑ i ∈ s with u i = j, f i ≤ b j) :
    ∑ i ∈ s, f i ≤ ∑ j ∈ s.image u, b j := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := s) (t := s.image u) (g := u)
    (fun i hi => Finset.mem_image_of_mem u hi) f]
  exact Finset.sum_le_sum h

theorem fibres_const [DecidableEq J] (s : Finset ι) (u : ι → J) (f : ι → ℝ)
    {c A : ℝ} (hc : 0 ≤ c) (ha : ((s.image u).card : ℝ) ≤ A)
    (h : ∀ j ∈ s.image u, ∑ i ∈ s with u i = j, f i ≤ c) :
    ∑ i ∈ s, f i ≤ A * c := by
  refine (sum_fibres s u f (fun _ => c) h).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right ha hc

/-- The four spatial powers are paid out of a single unit of cover.
This constant has no dependence on the size of the lattice. -/
def shell : ℝ := (8:ℝ)^4 * (1 - exp (-(1/2)))⁻¹

theorem shell_pos : 0 < shell := by
  have h : 0 < 1 - exp (-(1/2)) := sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num))
  unfold shell
  positivity

theorem sum_shells (s : Finset ι) (u : ι → ℕ) (f : ι → ℝ)
    {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ n ∈ s.image u,
      ∑ i ∈ s with u i = n, f i ≤ b * ((1 + (n:ℝ)) ^ 4 * exp (-(n : ℝ)))) :
    ∑ i ∈ s, f i ≤ b * shell := by
  calc
    _ ≤ ∑ n ∈ s.image u, b * ((1 + (n:ℝ)) ^ 4 * exp (-(n : ℝ))) :=
      sum_fibres s u f _ h
    _ ≤ ∑ n ∈ s.image u, b * (8 ^ 4 * exp (-(1/2) * (n:ℝ))) :=
      Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (shell_cost (Nat.cast_nonneg n)) hb
    _ ≤ _ := by
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (finite_decay _ (by norm_num : (0:ℝ) < 1/2)) (by positivity)) hb

#print axioms XuGap.Filled.sum_fibres
#print axioms XuGap.Filled.fibres_const
#print axioms XuGap.Filled.shell
#print axioms XuGap.Filled.shell_pos
#print axioms XuGap.Filled.sum_shells

end XuGap.Filled
/- Exact original #1766 source body: FilledSingle.lean -/

/-!
# From one group at a time to all groups in the torus

An input inequality on one set of original labels is used at
cover three. Only the number of possible sets at a *given*
root and cover enters the bound.
-/

noncomputable section
open Real
namespace XuGap.Filled

variable {Λ ι : Type} [DecidableEq Λ]

def onShell (s : Finset ι) (x : ι → Entry Λ) (n : ℕ) : Finset ι :=
  s.filter fun i => (x i).cover = n

def choices (s : Finset ι) (x : ι → Entry Λ) (n : ℕ) : Finset (Finset Λ) :=
  (onShell s x n).image fun i => (x i).labels

/-- Root-local hypotheses. The first cap is on the number of possible
sets of labels, the second on the total cost with that set. -/
structure Singles (s : Finset ι) (x : ι → Entry Λ) (G C H a : ℝ) : Prop where
  labels : ∀ i ∈ s, (x i).labels.Nonempty
  count : ∀ n, ((choices s x n).card : ℝ) ≤ G * (1 + (n:ℝ)) ^ 4
  raw : ∀ n, ∀ I ∈ choices s x n,
    ∑ i ∈ onShell s x n with (x i).labels = I, price 1 3 (x i)
      ≤ C * exp (I.card * (H - a))

theorem Singles.local_sum {s : Finset ι} {x : ι → Entry Λ}
    {r ρ G C H a : ℝ} (d : Singles s x G C H a)
    (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (ha : 0 ≤ a)
    (hr' : r ≤ ρ * exp (-H)) (hG : 0 ≤ G) (hC : 0 ≤ C) :
    ∑ i ∈ s, price r 2 (x i) ≤ (G * C * shell) * ρ * exp (-a) := by
  rw [show (G * C * shell) * ρ * exp (-a) =
    (G * (C * (ρ * exp (-a)))) * shell by ring]
  apply sum_shells s (fun i => (x i).cover) _ (by positivity)
  intro n _
  rw [show G * (C * (ρ * exp (-a))) * ((1 + (n:ℝ))^4 * exp (-(n:ℝ))) =
    G * (1+(n:ℝ))^4 * (C * (ρ * exp (-a)) * exp (-(n:ℝ))) by ring]
  refine fibres_const (onShell s x n) (fun i => (x i).labels) _ (by positivity) (d.count n) ?_
  intro I hI
  have hne : I.Nonempty := by
    rcases Finset.mem_image.mp hI with ⟨i, hi, rfl⟩
    exact d.labels i (Finset.mem_filter.mp hi).1
  refine same_price _ x I n hr hρ hρ' ha hr' hC hne ?_ (d.raw n I hI)
  intro i hi
  rcases Finset.mem_filter.mp hi with ⟨his, hie⟩
  exact ⟨hie, (Finset.mem_filter.mp his).2⟩

#print axioms XuGap.Filled.onShell
#print axioms XuGap.Filled.choices
#print axioms XuGap.Filled.Singles
#print axioms XuGap.Filled.Singles.local_sum

end XuGap.Filled
/- Exact original #1766 source body: FilledScale.lean -/

/-!
# A calendar of block ratios and raw bounds

d is the logarithm of M₀,ₗ. A positive separation constant c
will pay the mixed terms at large levels. P prices nonlinear
orders and T prices linear transport, including scalar output.
-/

noncomputable section
open Real
namespace XuGap.Filled

structure Scale where
  d : ℕ → ℝ
  P : ℕ → ℝ
  T : ℕ → ℝ
  c : ℝ
  δ : ℝ
  κ : ℝ
  p : ℝ
  F : ℝ
  U : ℝ
  mono : Monotone d
  lower : ∀ l : ℕ, (l:ℝ) * log 3 ≤ d l
  shifts : ∀ l, d (l+1) ≤ F * (1 + d l)
  linear : ∀ l, log (4*(1+T l)) ≤ F * (1 + d l)
  poly : ∀ l, P l ≤ U * exp (δ * d l)
  hc : 0 < c
  hd : 0 ≤ δ
  hk : 0 ≤ κ
  hp : 0 ≤ p
  hF : 0 ≤ F
  hU : 0 ≤ U
  hP : ∀ l, 0 ≤ P l
  hT : ∀ l, 0 ≤ T l

variable (S : Scale)

def Scale.A (l : ℕ) : ℝ := S.c * exp ((19 / 20) * S.d l)

def Scale.a (l : ℕ) : ℝ := 2 * S.δ * S.d l

def Scale.H (l : ℕ) : ℝ := S.κ * S.d l

theorem Scale.nonneg (l : ℕ) : 0 ≤ S.d l :=
  (mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by norm_num : (1:ℝ) ≤ 3))).trans (S.lower l)

theorem Scale.apos (l : ℕ) : 0 ≤ S.a l :=
  mul_nonneg (mul_nonneg (by norm_num) S.hd) (S.nonneg l)

theorem Scale.Hpos (l : ℕ) : 0 ≤ S.H l := mul_nonneg S.hk (S.nonneg l)

theorem Scale.Hmono : Monotone S.H :=
  fun _ _ h => mul_le_mul_of_nonneg_left (S.mono h) S.hk

/-- A finite onset, chosen before both the period and the cutoff. -/
structure Onset (S : Scale) where
  start : ℕ
  K : ℝ
  hK : 1 ≤ K
  early : ∀ l < start, S.T l + 2 ≤ K
  decay : ∀ l ≥ start, S.a l ≤ S.A l
  volume : ∀ l ≥ start, 5 * S.d l ≤ S.A l
  reserve : ∀ l ≥ start, 2 * S.p * S.H (l+1) + log (4*(1+S.T l)) ≤ S.A l

#print axioms XuGap.Filled.Scale
#print axioms XuGap.Filled.Scale.A
#print axioms XuGap.Filled.Scale.a
#print axioms XuGap.Filled.Scale.H
#print axioms XuGap.Filled.Scale.nonneg
#print axioms XuGap.Filled.Scale.apos
#print axioms XuGap.Filled.Scale.Hpos
#print axioms XuGap.Filled.Scale.Hmono
#print axioms XuGap.Filled.Onset

end XuGap.Filled
/- Exact original #1766 source body: FilledCap.lean -/

/-!
# Uniform majorants and the radii

An early polynomial loss is paid only a fixed number of times.
At late levels use one bound for both kinds of arrays and
a stronger one for mixed arrays and scalars.
-/

noncomputable section
open Real
namespace XuGap.Filled

variable {S : Scale} (O : Onset S)

def Onset.cap (l : ℕ) : ℝ :=
  if l < O.start then O.K ^ (O.start - l) else exp (-S.a l)

def Onset.mixed (l : ℕ) : ℝ :=
  if l < O.start then O.K ^ (O.start - l) else exp (-S.A l)

def Onset.radius (ρ : ℝ) (l : ℕ) : ℝ := ρ * exp (-S.H (max l O.start))

theorem Onset.cap_pos (l : ℕ) : 0 < O.cap l := by
  unfold Onset.cap
  split
  · exact pow_pos (zero_lt_one.trans_le O.hK) _
  · exact exp_pos _

theorem Onset.mixed_pos (l : ℕ) : 0 < O.mixed l := by
  unfold Onset.mixed
  split
  · exact pow_pos (zero_lt_one.trans_le O.hK) _
  · exact exp_pos _

theorem Onset.mix_le (l : ℕ) : O.mixed l ≤ O.cap l := by
  unfold Onset.mixed Onset.cap
  split
  · exact le_rfl
  · next h => exact exp_le_exp.mpr (neg_le_neg (O.decay _ (le_of_not_gt h)))

theorem Onset.cap_le (l : ℕ) : O.cap l ≤ O.K ^ (O.start - l) := by
  unfold Onset.cap
  split
  · exact le_rfl
  · exact (exp_le_one_iff.mpr (neg_nonpos.mpr (S.apos l))).trans (one_le_pow₀ O.hK)

theorem Onset.local_le (l : ℕ) : exp (-S.a l) ≤ O.cap l := by
  unfold Onset.cap
  split
  · exact (exp_le_one_iff.mpr (neg_nonpos.mpr (S.apos l))).trans (one_le_pow₀ O.hK)
  · exact le_rfl

theorem Onset.early_cap {l : ℕ} (h : l < O.start) :
    (S.T l + 2) * O.cap (l+1) ≤ O.mixed l := by
  rw [Onset.mixed, if_pos h,
    show O.start - l = O.start - (l+1) + 1 by omega, pow_succ']
  exact mul_le_mul (O.early _ h) (O.cap_le _) (O.cap_pos _).le (zero_le_one.trans O.hK)

theorem Onset.radius_pos {ρ : ℝ} (hρ : 0 < ρ) (l : ℕ) : 0 < O.radius ρ l :=
  mul_pos hρ (exp_pos _)

theorem Onset.radius_le {ρ : ℝ} (hρ : 0 ≤ ρ) (l : ℕ) :
    O.radius ρ l ≤ ρ * exp (-S.H l) :=
  mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg <| S.Hmono (le_max_left _ _))) hρ

theorem Onset.radius_zero {ρ : ℝ} (hρ : 0 ≤ ρ) (l : ℕ) :
    O.radius ρ l ≤ O.radius ρ 0 := by
  unfold Onset.radius
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg <|
    S.Hmono (max_le_max (Nat.zero_le l) le_rfl))) hρ

theorem Onset.radius_fixed {ρ : ℝ} (hρ : 0 ≤ ρ) {l : ℕ} (h : O.start ≤ l) :
    O.radius ρ 0 ≤ O.radius ρ (l+1) * exp (S.H (l+1)) := by
  rw [Onset.radius, Onset.radius, max_eq_left (show O.start ≤ l+1 by omega),
    mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
  exact mul_le_of_le_one_right hρ (exp_le_one_iff.mpr (neg_nonpos.mpr (S.Hpos _)))

#print axioms XuGap.Filled.Onset.cap
#print axioms XuGap.Filled.Onset.mixed
#print axioms XuGap.Filled.Onset.radius
#print axioms XuGap.Filled.Onset.cap_pos
#print axioms XuGap.Filled.Onset.mixed_pos
#print axioms XuGap.Filled.Onset.mix_le
#print axioms XuGap.Filled.Onset.cap_le
#print axioms XuGap.Filled.Onset.local_le
#print axioms XuGap.Filled.Onset.early_cap
#print axioms XuGap.Filled.Onset.radius_pos
#print axioms XuGap.Filled.Onset.radius_le
#print axioms XuGap.Filled.Onset.radius_zero
#print axioms XuGap.Filled.Onset.radius_fixed

end XuGap.Filled
/- Exact original #1766 source body: FilledOrders.lean -/

/-!
# Summing the marked orders with no dependence on the total degree
-/

noncomputable section
open Real
namespace XuGap.Filled

/-- Cost of unrestricted assignment of distinguished hits,
with the exponential divisor. -/
theorem assignment (k : ℕ) : (k:ℝ)^k / k.factorial ≤ exp 1 ^ k := by
  rw [← exp_nat_mul, mul_one]
  exact pow_div_factorial_le_exp k (Nat.cast_nonneg _) k

/-- Order j is the part with j+2 occurrences. -/
def orders (s : Finset ℕ) (P D : ℝ) : ℝ :=
  ∑ j ∈ s, P^(j+1) * D^(j+2)

theorem orders_mono (s : Finset ℕ) {P D D' : ℝ}
    (hP : 0 ≤ P) (hD : 0 ≤ D) (h : D ≤ D') : orders s P D ≤ orders s P D' :=
  Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD h _)
    (pow_nonneg hP (j+1))

theorem orders_geom (s : Finset ℕ) {P D : ℝ} (hP : 0 ≤ P) (hD : 0 ≤ D)
    (h : P * D ≤ 1/2) : orders s P D ≤ 2 * P * D ^ 2 := by
  have hgeom : ∑ j ∈ s, (P * D)^j ≤ 2 := by
    refine (finite_geom s (mul_nonneg hP hD) (by linarith)).trans ?_
    have hd : 0 < 1 - P * D := by linarith
    rw [inv_le_iff_one_le_mul₀ hd]
    linarith
  calc
    _ = (∑ j ∈ s, (P*D)^j) * (P * D^2) := by
      unfold orders
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_pow, pow_add, pow_add]
      ring
    _ ≤ 2 * (P * D^2) := mul_le_mul_of_nonneg_right hgeom (by positivity)
    _ = _ := by ring

theorem orders_small (s : Finset ℕ) {P D : ℝ} (hP : 0 ≤ P) (hD : 0 ≤ D)
    (h : P * D ≤ 1/2) : orders s P D ≤ D := by
  refine (orders_geom s hP hD h).trans ?_
  linarith [mul_le_mul_of_nonneg_right h hD]

/-- The same labelled linear term and **all** higher orders at a root. -/
theorem raw_sum (s : Finset ℕ) {P T g q B : ℝ}
    (hP : 0 ≤ P) (hT : 0 ≤ T) (hg : 0 ≤ g) (hq : 0 ≤ q)
    (hg' : g ≤ B) (hq' : q ≤ B) (h : P * (2*B) ≤ 1/2) :
    T*q + orders s P (g+q) ≤ (T+2)*B := by
  have h' : P * (g+q) ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left (by linarith : g + q ≤ 2*B) hP).trans h
  linarith [orders_small s hP (add_nonneg hg hq) h', mul_le_mul_of_nonneg_left hq' hT]

#print axioms XuGap.Filled.assignment
#print axioms XuGap.Filled.orders
#print axioms XuGap.Filled.orders_mono
#print axioms XuGap.Filled.orders_geom
#print axioms XuGap.Filled.orders_small
#print axioms XuGap.Filled.raw_sum

end XuGap.Filled
/- Exact original #1766 source body: FilledSheet.lean -/

/-!
# The analytic inputs kept below the all-cell bound

There is no requirement that the family of entries be finite.
Positive estimates are imposed on arbitrary finite subfamilies
at a root. The indexing types may change between levels.
-/

noncomputable section
open Real
namespace XuGap.Filled

variable {Λ : Type}

structure Sheet (Λ : Type) where
  root : Type
  index : Type
  x : index → Entry Λ
  localSet : root → Set index
  crossSet : root → Set index

variable (D : Sheet Λ)

/-- Sum, then bound uniformly in the root. -/
def Sheet.bound (E : D.root → Set D.index) (r b : ℝ) : Prop :=
  ∀ z, ∀ s : Finset D.index, (↑s : Set D.index) ⊆ E z →
    ∑ i ∈ s, price r 2 (D.x i) ≤ b

theorem Sheet.weaken {E : D.root → Set D.index} {r R a b : ℝ}
    (h : D.bound E R a) (hr : 0 ≤ r) (hr' : r ≤ R) (ha : a ≤ b) :
    D.bound E r b := by
  intro z s hs
  exact (Finset.sum_le_sum fun i _ => price_mono hr hr' le_rfl (D.x i)).trans <|
    (h z s hs).trans ha

/-- Mixed output, including the newly extracted mixed scalars. A
linear term can only come from the mixed input. This estimate uses
the *input* radius, and still has four units of cover on the output. -/
def rawStep (S : Scale) (l : ℕ) (D' : Sheet Λ) (r : ℝ) : Prop :=
  ∀ g q : ℝ, 0 ≤ g → 0 ≤ q → S.P l * (g+q) ≤ 1/2 →
    D'.bound D'.localSet r g → D'.bound D'.crossSet r q →
    ∀ z, ∀ s : Finset D.index, (↑s : Set D.index) ⊆ D.crossSet z →
      ∃ t : Finset ℕ, ∑ i ∈ s, price r 4 (D.x i) ≤ S.T l * q + orders t (S.P l) (g+q)

/-- Every selected mixed term sees at least two groups. The
separation hypothesis counts distinct groups, including groups
with more than one original label. -/
def separated (S : Scale) (l : ℕ) : Prop :=
  ∀ z, ∀ i ∈ D.crossSet z, ∃ m : ℕ, 2 ≤ m ∧
    ((D.x i).labels.card:ℝ) ≤ S.p * m ∧ S.A l * ((m:ℝ) - 1) ≤ (D.x i).cover

/-- Finite-cutoff data. Nothing is assumed on other periods here. -/
structure Inputs [DecidableEq Λ] (S : Scale) (O : Onset S) (Y : ℕ → Sheet Λ)
    (N : ℕ) (G C : ℝ) : Prop where
  hG : 0 ≤ G
  hC : 0 ≤ C
  one : ∀ l ≤ N, ∀ z, ∀ s : Finset (Y l).index, (↑s : Set (Y l).index) ⊆ (Y l).localSet z →
    Singles s (Y l).x G C (S.H l) (S.a l)
  bare : ∀ z, (Y N).crossSet z = ∅
  apart : ∀ l < N, O.start ≤ l → separated (Y l) S l
  hits : ∀ l < N, ∀ r : ℝ, 0 < r → r ≤ 1 → rawStep (Y l) S l (Y (l+1)) r

#print axioms XuGap.Filled.Sheet
#print axioms XuGap.Filled.Sheet.bound
#print axioms XuGap.Filled.Sheet.weaken
#print axioms XuGap.Filled.rawStep
#print axioms XuGap.Filled.separated
#print axioms XuGap.Filled.Inputs

end XuGap.Filled
/- Exact original #1766 source body: FilledTree.lean -/

/-!
# A positive calculation with adaptive choices of roots

Read a derivation from its conclusion to its leaves. At a hit
the next calculation, including its chosen roots, can depend on
the full entry just seen. At a split, distribute a nonnegative
budget among the different templates. A branch may terminate
with smaller or zero cost, for instance on a repeated label.
-/

noncomputable section
namespace XuGap.Filled

variable {Λ : Type}

/-- The indices are the number of remaining marked hits, the
unmarked allowance, and the cost, in this order. E is empty
for linear propagation of a mixed set. -/
inductive Funded (D : Sheet Λ) (r : ℝ) (E : D.root → Set D.index) : ℕ → ℝ → ℝ → Prop
  | leaf {c x : ℝ} (h : x ≤ c) : Funded D r E 0 c x
  | shrink {k : ℕ} {c x y : ℝ} (h : Funded D r E k c y) (hy : x ≤ y) : Funded D r E k c x
  | split {J : Type} {k : ℕ} (s : Finset J) (a b : J → ℝ) {c : ℝ}
      (cap : ∑ i ∈ s, a i ≤ c)
      (sub : ∀ i ∈ s, Funded D r E k (a i) (b i)) :
      Funded D r E k c (∑ i ∈ s, b i)
  | hit {k : ℕ} {c : ℝ} (hc : 0 ≤ c) (z u : D.root) (s t : Finset D.index)
      (hs : (↑s : Set D.index) ⊆ E z) (ht : (↑t : Set D.index) ⊆ D.crossSet u)
      (a b : D.index → ℝ)
      (left : ∀ i ∈ s, Funded D r E k c (a i))
      (right : ∀ i ∈ t, Funded D r E k c (b i)) :
      Funded D r E (k+1) c
        ((∑ i ∈ s, price r 2 (D.x i) * a i) + ∑ i ∈ t, price r 2 (D.x i) * b i)

variable {D : Sheet Λ} {E : D.root → Set D.index} {r g q : ℝ}

theorem hit_sum (s : Finset D.index) (a : D.index → ℝ) {A b : ℝ}
    (hr : 0 ≤ r) (hA : 0 ≤ A) (hc : ∑ i ∈ s, price r 2 (D.x i) ≤ b)
    (h : ∀ i ∈ s, a i ≤ A) :
    ∑ i ∈ s, price r 2 (D.x i) * a i ≤ b * A := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc hA)
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi)
    (price_nonneg hr _ _)

theorem Funded.sum {k : ℕ} {c x : ℝ} (h : Funded D r E k c x)
    (hr : 0 ≤ r) (hg : 0 ≤ g) (hq : 0 ≤ q)
    (hl : D.bound E r g) (hm : D.bound D.crossSet r q) :
    x ≤ c * (g+q)^k := by
  induction h with
  | leaf h => simpa using h
  | shrink _ h ih => exact h.trans ih
  | @split J j s a b c cap _ ih =>
    refine (Finset.sum_le_sum ih).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right cap (pow_nonneg (add_nonneg hg hq) _)
  | @hit j c hc z u s t hs ht a b _ _ ih₁ ih₂ =>
    have hA := mul_nonneg hc (pow_nonneg (add_nonneg hg hq) j)
    refine (add_le_add (hit_sum s a hr hA (hl z s hs) ih₁)
      (hit_sum t b hr hA (hm u t ht) ih₂)).trans_eq ?_
    rw [pow_succ]
    ring

#print axioms XuGap.Filled.Funded
#print axioms XuGap.Filled.hit_sum
#print axioms XuGap.Filled.Funded.sum

end XuGap.Filled
/- Added continuation adapter -/

/-! Actual positive selected-template funding adapters for #1766.
Each leaf of an outer traversal may choose its continuation
after the full preceding selected-entry trace has been fixed.
This is not multiplication of aggregate input hit bounds. -/
noncomputable section
namespace XuGap.Filled
open scoped BigOperators
variable {Λ : Type} {D : Sheet Λ} {r : ℝ} {E : D.root → Set D.index}

/-- Preassign a fixed nonnegative factor (in particular two for
the actual finite witness of countable positive expansion). -/
theorem Funded.originalScaleRight851 {k : ℕ} {c x : ℝ}
    (h : Funded D r E k c x) (v : ℝ) (hv : 0 ≤ v) :
    Funded D r E k (c*v) (x*v) := by
  induction h with
  | leaf h => exact Funded.leaf (mul_le_mul_of_nonneg_right h hv)
  | shrink _ hy ih => exact Funded.shrink ih (mul_le_mul_of_nonneg_right hy hv)
  | @split J k s a b c cap sub ih =>
    have cap' : ∑ i ∈ s, a i*v ≤ c*v := by
      rw [←Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right cap hv
    have h' := Funded.split s (fun i=>a i*v) (fun i=>b i*v) cap' ih
    simpa only [Finset.sum_mul] using h'
  | @hit k c hc z u s t hs ht a b l rr ih₁ ih₂ =>
    have h' := Funded.hit (mul_nonneg hc hv) z u s t hs ht
      (fun i=>a i*v) (fun i=>b i*v) ih₁ ih₂
    simpa only [add_mul,Finset.sum_mul,mul_assoc] using h'

theorem Funded.originalRaiseCap851 {k : ℕ} {c c' x : ℝ}
    (h : Funded D r E k c x) (hc : c ≤ c') :
    Funded D r E k c' x := by
  classical
  have h' : Funded D r E k c'
      (∑ i ∈ ({()} : Finset Unit), x) :=
    Funded.split ({()} : Finset Unit) (fun _=>c) (fun _=>x)
      (by simpa using hc) (fun _ _=>h)
  simpa using h'

/-- The actual adaptive traversal with a continuation at every
terminal physical record. j,d are its fixed subsequent hit
order and uniform cap; the outer phase still uses its original
number of hits k and allowance c. A leaf commits the genuine
nonnegative local template weight before its record-specific
continuation is read. -/
inductive OriginalContinuationFunded851 (D : Sheet Λ) (r : ℝ)
    (E : D.root → Set D.index) (j : ℕ) (d : ℝ) :
    ℕ → ℝ → ℝ → Prop
  | leaf {c x y : ℝ} (hx : 0 ≤ x) (hcap : x ≤ c)
      (next : Funded D r E j d y) :
      OriginalContinuationFunded851 D r E j d 0 c (x*y)
  | shrink {k : ℕ} {c x y : ℝ}
      (h : OriginalContinuationFunded851 D r E j d k c y) (hy : x ≤ y) :
      OriginalContinuationFunded851 D r E j d k c x
  | split {J : Type} {k : ℕ} (s : Finset J) (a b : J → ℝ) {c : ℝ}
      (cap : ∑ i ∈ s, a i ≤ c)
      (sub : ∀ i ∈ s, OriginalContinuationFunded851 D r E j d k (a i) (b i)) :
      OriginalContinuationFunded851 D r E j d k c (∑ i ∈ s, b i)
  | hit {k : ℕ} {c : ℝ} (hc : 0 ≤ c) (z u : D.root) (s t : Finset D.index)
      (hs : (↑s : Set D.index) ⊆ E z) (ht : (↑t : Set D.index) ⊆ D.crossSet u)
      (a b : D.index → ℝ)
      (left : ∀ i ∈ s, OriginalContinuationFunded851 D r E j d k c (a i))
      (right : ∀ i ∈ t, OriginalContinuationFunded851 D r E j d k c (b i)) :
      OriginalContinuationFunded851 D r E j d (k+1) c
        ((∑ i ∈ s, price r 2 (D.x i) * a i) + ∑ i ∈ t, price r 2 (D.x i) * b i)

/-- Append the record-dependent, uniformly funded continuation at
all leaves of the actual outer traversal. Subsequent hit order
adds and genuine chosen caps multiply. No new input hit for an
already integrated subcomponent is introduced. -/
theorem OriginalContinuationFunded851.append {j k : ℕ} {d c x : ℝ}
    (h : OriginalContinuationFunded851 D r E j d k c x) (hd : 0 ≤ d) :
    Funded D r E (k+j) (c*d) x := by
  induction h with
  | @leaf c x y hx hcap next =>
    have h' : Funded D r E j (x*d) (x*y) := by
      simpa only [mul_comm] using (next.originalScaleRight851 x hx)
    simpa only [zero_add] using h'.originalRaiseCap851 (mul_le_mul_of_nonneg_right hcap hd)
  | shrink _ hy ih => exact Funded.shrink ih hy
  | @split J k s a b c cap sub ih =>
    apply Funded.split s (fun i=>a i*d) b
    · rw [←Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right cap hd
    · exact ih
  | @hit k c hc z u s t hs ht a b l rr ih₁ ih₂ =>
    have h' := Funded.hit (mul_nonneg hc hd) z u s t hs ht a b ih₁ ih₂
    have he : k+1+j=k+j+1 := by omega
    rw [he]
    exact h'

#print axioms XuGap.Filled.Funded.originalScaleRight851
#print axioms XuGap.Filled.Funded.originalRaiseCap851
#print axioms XuGap.Filled.OriginalContinuationFunded851.append

end XuGap.Filled
