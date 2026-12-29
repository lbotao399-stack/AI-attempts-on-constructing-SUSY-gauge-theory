import FermionGraph

/-!
# Exact remainder of the original two marked columns on the occupied graph
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1200000
variable {ι κ τ : Type} {H K V : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]

open XuGap.ActualFiniteSU2OverlapU01 (Config Site Slot linkMeasure)
open Submodule Filter Topology MeasureTheory
variable {n m k r K : ℕ} [NeZero n] {U : Config n} {B : ℝ} {s : Selection}
variable {d : Band U B} {Z : Reading d m} {u v : Fields n}
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000

variable (o : Ordered Z) (p : PairedRead d.F u v) (l : m+4 = 6*n^4)
    (ne : Z.D.det ≠ 0)

def leading (U : Config n) (L : List Stencil) (f g : Site n → ℝ) :=
  wordTimes (asWords (stencilList L U f)) (asWords (stencilList L U g))

def remainder (Z : Reading d m) (u v : Fields n) (L : List Stencil)
    (f g : Site n → ℝ) (w : ℝ) (x : State n) :=
  (w:ℂ)⁻¹ • x - plainAction (initialLetter d) (leading U L f g) (oriented Z u v)

/-- All terms other than the prescribed product, with their original order.
This is the combined two-label remainder after expanding the regular factor. -/
def combined (U : Config n) (L : List Stencil) (f g : Site n → ℝ)
    (P : WordSum n) : Increments n where
  first := asWords (stencilList L U f)
  second := asWords (stencilList L U g)
  extraFirst := []
  extraSecond := []
  joint := P
  interaction := []

theorem combined_source (U : Config n) (L : List Stencil) (f g : Site n → ℝ)
    (P : WordSum n) :
    (combined U L f g P).source 0 = leading U L f g ++ P := by
  simp only [Increments.source,combined,markedWords,extraSeries,List.append_nil,
    times_unit_right,leading]

variable (L : List Stencil) (f g : Site n → ℝ) {w : ℝ} (x : State n)

theorem combined_normal (d : Band U B) (D : ℝ) (s : Selection) {P : WordSum n}
    {e : ℝ} (he : 0 ≤ e) (cost : wordCost (wordRadius d D s) P ≤ e*((n:ℝ)^4)^2) :
    NormalTerms d D s L f g (combined U L f g P) e := by
  exact ⟨rfl,rfl,show 0 ≤ e*(n:ℝ)^4 by positivity,show 0 ≤ e*(n:ℝ)^4 by positivity,cost,he⟩

omit [NeZero n] in
theorem plain_append (A : Source n → State n →ₗ[ℂ] State n) (P Q : WordSum n) (x : State n) :
    plainAction A (P++Q) x = plainAction A P x + plainAction A Q x := by simp [plainAction]

theorem combined_vector (hw : 0 < w) {P : WordSum n}
    (eq : plainAction (initialLetter d) P (oriented Z u v) = remainder Z u v L f g w x) :
    (w:ℂ) • plainAction (initialLetter d) ((combined U L f g P).source 0)
      (oriented Z u v) = x := by
  rw [combined_source,plain_append,eq,remainder,add_comm _ (_ - _),sub_add_cancel,
    smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hw.ne')]

include o p l ne in
theorem combined_read (hw : 0 < w) {P : WordSum n}
    (eq : plainAction (initialLetter d) P (oriented Z u v) = remainder Z u v L f g w x) :
    w * (wordRead Z (fourColumns u v) ((combined U L f g P).source 0)).re =
      (⟪plusKet n,x⟫_ℂ).re := by
  rw [oriented_sum o p l ne,←Complex.re_ofReal_mul,←inner_smul_right,
    combined_vector L f g x hw eq]

theorem combined_exact (hw : 0 < w) :
    let P := decoded o p l ne (remainder Z u v L f g w x)
    (w:ℂ) • plainAction (initialLetter d) ((combined U L f g P).source 0)
      (oriented Z u v) = x ∧
    w * (wordRead Z (fourColumns u v) ((combined U L f g P).source 0)).re =
      (⟪plusKet n,x⟫_ℂ).re :=
  ⟨combined_vector L f g x hw (decode o p l ne _),combined_read o p l ne L f g x hw (decode o p l ne _)⟩

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.combined_source
#print axioms XuGap.MagneticGrid.Centered.combined_normal
#print axioms XuGap.MagneticGrid.Centered.plain_append
#print axioms XuGap.MagneticGrid.Centered.combined_vector
#print axioms XuGap.MagneticGrid.Centered.combined_read
#print axioms XuGap.MagneticGrid.Centered.combined_exact

/-!
# The infimum of original weighted word costs over exact representatives
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1200000
variable {ι κ τ : Type} {H K V : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]

open XuGap.ActualFiniteSU2OverlapU01 (Config Site Slot linkMeasure)
open Submodule Filter Topology MeasureTheory
variable {n m k r K : ℕ} [NeZero n] {U : Config n} {B : ℝ} {s : Selection}
variable {d : Band U B} {Z : Reading d m} {u v : Fields n}
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000

def prices (Z : Reading d m) (u v : Fields n) (r : ℝ) (x : State n) : Set ℝ :=
  {t | ∃ P : WordSum n, plainAction (initialLetter d) P (oriented Z u v) = x ∧
    wordCost r P = t}

def price (Z : Reading d m) (u v : Fields n) (r : ℝ) (x : State n) :=
  sInf (prices Z u v r x)

variable (o : Ordered Z) (p : PairedRead d.F u v) (l : m+4 = 6*n^4)
    (ne : Z.D.det ≠ 0) {r D : ℝ} (x : State n)

include o p l ne in
theorem prices_exist (r : ℝ) : (prices Z u v r x).Nonempty :=
  ⟨_,decoded o p l ne x,decode o p l ne x,rfl⟩

theorem prices_nonneg (hr : 0 ≤ r) : 0 ∈ lowerBounds (prices Z u v r x) := by
  rintro _ ⟨P,_,rfl⟩
  exact wordCost_pos hr P

theorem price_le (hr : 0 ≤ r) (P : WordSum n)
    (e : plainAction (initialLetter d) P (oriented Z u v) = x) :
    price Z u v r x ≤ wordCost r P :=
  csInf_le ⟨0,prices_nonneg x hr⟩ ⟨P,e,rfl⟩

theorem price_decode (hr : 0 ≤ r) :
    price Z u v r x ≤ wordCost r (decoded o p l ne x) :=
  price_le x hr _ (decode o p l ne x)

include o p l ne in
theorem price_nonneg (hr : 0 ≤ r) : 0 ≤ price Z u v r x :=
  le_csInf (prices_exist o p l ne x r) (prices_nonneg x hr)

include o p l ne in
theorem near_price {c : ℝ} (t : price Z u v r x < c) :
    ∃ P : WordSum n, plainAction (initialLetter d) P (oriented Z u v) = x ∧ wordCost r P < c := by
  obtain ⟨_,⟨P,h,rfl⟩,b⟩ := exists_lt_of_csInf_lt (prices_exist o p l ne x r) t
  exact ⟨P,h,b⟩

omit [NeZero n] in
theorem cost_mono {r t : ℝ} (pr : 0 ≤ r) (le : r ≤ t) (P : WordSum n) :
    wordCost r P ≤ wordCost t P := by
  induction P with
  | nil => exact le_rfl
  | cons z P ih =>
    change wordWeight r z + wordCost r P ≤ wordWeight t z + wordCost t P
    exact add_le_add (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pr le _) (wordSize_nonneg _)) (norm_nonneg _)) ih

include o p l ne in
theorem price_controls (hr : 1 ≤ r) :
    ‖x‖ ≤ price Z u v r x * ‖filled (graphColumns Z)‖ := by
  have a := graph_gain_one o
  have pos : 0 < ‖filled (graphColumns Z)‖ := zero_lt_one.trans_le a
  apply (div_le_iff₀ pos).mp
  apply le_csInf (prices_exist o p l ne x r)
  rintro _ ⟨P,rfl,rfl⟩
  refine (div_le_iff₀ pos).mpr ((plain_bound (projected_bounded d) P _).trans ?_)
  rw [oriented,norm_smul,(end_line o p l ne).2,one_mul]
  exact mul_le_mul_of_nonneg_right (cost_mono zero_le_one hr P) (norm_nonneg _)

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.prices_exist
#print axioms XuGap.MagneticGrid.Centered.prices_nonneg
#print axioms XuGap.MagneticGrid.Centered.price_le
#print axioms XuGap.MagneticGrid.Centered.price_decode
#print axioms XuGap.MagneticGrid.Centered.price_nonneg
#print axioms XuGap.MagneticGrid.Centered.near_price
#print axioms XuGap.MagneticGrid.Centered.cost_mono
#print axioms XuGap.MagneticGrid.Centered.price_controls

/-!
# All degrees of the regular exponential converge with the original factorial
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1200000
variable {ι κ τ : Type} {H K V : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]

open XuGap.ActualFiniteSU2OverlapU01 (Config Site Slot linkMeasure)
open Submodule Filter Topology MeasureTheory
variable {n m k r K : ℕ} [NeZero n] {U : Config n} {B : ℝ} {s : Selection}
variable {d : Band U B} {Z : Reading d m} {u v : Fields n}
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000

variable (A : Source n → State n →ₗ[ℂ] State n) (P Q R : WordSum n) (x : State n)

omit [NeZero n] in
theorem plain_right :
    plainAction A (wordTimes P (Q++R)) x =
      plainAction A (wordTimes P Q) x + plainAction A (wordTimes P R) x := by
  induction P with
  | nil => simp [wordTimes,plainAction]
  | cons z P ih =>
    simp only [wordTimes,List.flatMap_cons,List.map_append,plain_append] at ih ⊢
    rw [ih]
    abel

omit [NeZero n] in
theorem plain_next (z : Increments n) (k : ℕ) :
    plainAction A (z.source (k+1)) x - plainAction A (z.source k) x =
      plainAction A (wordTimes z.raw (seriesPart z.interaction k)) x := by
  rw [Increments.source,Increments.source,markedWords,markedWords,extraSeries,←List.append_assoc,
    plain_right,add_sub_cancel_left]
  rfl

omit [NeZero n] in
theorem plain_remainder (z : Increments n) (k : ℕ) :
    plainAction A (z.source k) x - plainAction A (wordTimes z.first z.second) x =
      plainAction A (z.rest k) x := by
  rw [Increments.source,markedWords,Increments.rest,plain_right,times_unit_right,spentWords]
  simp only [times_append_left,plain_append,plain_right]
  abel

omit [NeZero n] in
theorem series_cost_exact (h : boundedLetters A) (z : Increments n) (k : ℕ) :
    dist (plainAction A (z.source k) x) (plainAction A (z.source (k+1)) x) ≤
      wordCost 1 z.raw * (wordCost 1 z.interaction ^ (k+1) / ((k+1).factorial:ℝ)) * ‖x‖ := by
  rw [dist_comm,dist_eq_norm,plain_next]
  refine (plain_bound h _ _).trans_eq ?_
  rw [wordCost_mul,seriesPart,scale_cost,norm_inv,Complex.norm_natCast,power_cost]
  ring

omit [NeZero n] in
theorem full_vector (h : boundedLetters A) (z : Increments n) :
    ∃ y : State n, Tendsto (fun k => plainAction A (z.source k) x) atTop (𝓝 y) := by
  apply cauchySeq_tendsto_of_complete
  apply cauchySeq_of_summable_dist
  have t := (summable_nat_add_iff 1).mpr (Real.summable_pow_div_factorial (wordCost 1 z.interaction))
  exact Summable.of_nonneg_of_le (fun _ => dist_nonneg)
    (series_cost_exact A x h z) ((t.mul_left (wordCost 1 z.raw)).mul_right ‖x‖)

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.plain_right
#print axioms XuGap.MagneticGrid.Centered.plain_next
#print axioms XuGap.MagneticGrid.Centered.plain_remainder
#print axioms XuGap.MagneticGrid.Centered.series_cost_exact
#print axioms XuGap.MagneticGrid.Centered.full_vector

/-!
# Closed bounds for convergent sums in the original weighted word cost
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1200000
variable {ι κ τ : Type} {H K V : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]

open XuGap.ActualFiniteSU2OverlapU01 (Config Site Slot linkMeasure)
open Submodule Filter Topology MeasureTheory
variable {n m k r K : ℕ} [NeZero n] {U : Config n} {B : ℝ} {s : Selection}
variable {d : Band U B} {Z : Reading d m} {u v : Fields n}
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000

variable (o : Ordered Z) (p : PairedRead d.F u v) (l : m+4 = 6*n^4)
    (ne : Z.D.det ≠ 0) {r D : ℝ}

theorem decoded_cost (r : ℝ) (x : State n) :
    wordCost r (decoded o p l ne x) =
      ∑ s : Finset (sectorSlots Z),
        ‖⟪ket (createMode Z) (input Z) s.toList,undo o p l ne x⟫_ℂ‖ *
        (r ^ s.toList.length * wordSize (s.toList.map (direction Z))) := by
  simp only [wordCost,decoded,modeWords,List.map_map,sum_map_toList,
    Function.comp_apply,wordWeight,List.length_map]

theorem decoded_continuous (r : ℝ) :
    Continuous (fun x => wordCost r (decoded o p l ne x)) := by
  simp only [decoded_cost]
  refine continuous_finset_sum _ fun s _ => ?_
  exact (continuous_const.inner (undo o p l ne).toLinearMap.continuous_of_finiteDimensional).norm.mul
    continuous_const

theorem decoded_zero (r : ℝ) : wordCost r (decoded o p l ne 0) = 0 := by
  simp only [decoded_cost,map_zero,inner_zero_right,norm_zero,zero_mul,sum_const_zero]

theorem from_finite (hr : 0 ≤ r) (x : State n) (P : WordSum n) :
    price Z u v r x ≤ wordCost r P +
      wordCost r (decoded o p l ne (x - plainAction (initialLetter d) P (oriented Z u v))) := by
  rw [←wordCost_append]
  exact price_le x hr _ (by rw [plain_append,decode,add_comm _ (_ - _),sub_add_cancel])

include o p l ne in
theorem from_limit {α : Type*} {a : Filter α} [a.NeBot] (hr : 0 ≤ r) (x : State n)
    (P : α → WordSum n) (b : ℝ)
    (e : ∀ᶠ i in a, wordCost r (P i) ≤ b)
    (h : Tendsto (fun i => plainAction (initialLetter d) (P i) (oriented Z u v)) a (𝓝 x)) :
    price Z u v r x ≤ b := by
  have t := ((decoded_continuous o p l ne r).tendsto _).comp
    ((tendsto_const_nhds (x:=x)).sub h)
  rw [sub_self,decoded_zero] at t
  have w := t.const_add b
  rw [add_zero] at w
  apply ge_of_tendsto w
  filter_upwards [e] with i q
  exact (from_finite o p l ne hr x (P i)).trans (add_le_add q le_rfl)

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.decoded_cost
#print axioms XuGap.MagneticGrid.Centered.decoded_continuous
#print axioms XuGap.MagneticGrid.Centered.decoded_zero
#print axioms XuGap.MagneticGrid.Centered.from_finite
#print axioms XuGap.MagneticGrid.Centered.from_limit

/-!
# Weighted bound for the full marked vector and its signed measurement
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1200000
variable {ι κ τ : Type} {H K V : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]

open XuGap.ActualFiniteSU2OverlapU01 (Config Site Slot linkMeasure)
open Submodule Filter Topology MeasureTheory
variable {n m k r K : ℕ} [NeZero n] {U : Config n} {B : ℝ} {s : Selection}
variable {d : Band U B} {Z : Reading d m} {u v : Fields n}
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000

variable (o : Ordered Z) (p : PairedRead d.F u v) (l : m+4 = 6*n^4)
    (ne : Z.D.det ≠ 0) {r D : ℝ}

variable {e : ℝ} {z : Increments n} {f g : Site n → ℝ} {L : List Stencil}

include o p l ne in
theorem vector_budget (hr : 0 ≤ D) (pf : unitTest f) (pg : unitTest g)
    (c : NormalTerms d D s L f g z e) (small : e ≤ 1/2) :
    ∃ y : State n, Tendsto (fun k => plainAction (initialLetter d) (z.source k) (oriented Z u v))
      atTop (𝓝 y) ∧ price Z u v (wordRadius d D s)
      (y - plainAction (initialLetter d) (leading U L f g) (oriented Z u v))
        ≤ (e*(14*leadingBudget d D s L^2))*(n:ℝ)^8 := by
  obtain ⟨y,hy⟩ := full_vector _ (oriented Z u v) (projected_bounded d) z
  have r₀ := wordRadius_nonneg hr d s
  refine ⟨y,hy,from_limit o p l ne (a:=atTop) r₀ _ z.rest _ (Eventually.of_forall
    (volume_bound r₀ (leading_one _ _ _ _) ((wordCost_pos r₀ _).trans c.unmarked)
      small (normal_control pf pg c))) ?_⟩
  simp only [←plain_remainder,c.first,c.second,leading]
  exact hy.sub_const _

include o p l ne in
theorem measure_price (hr : 0 ≤ D) (h : loops (seam U) (D*(n:ℝ)⁻¹^2))
    (g₀ : ready s B n K) (q : U ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4)) (x : State n) :
    ‖⟪plusKet n,x⟫_ℂ‖ ≤ Z.D.det.re *
      (zeroCost D B d.A^4*(n:ℝ)⁻¹^8*price Z u v (wordRadius d D s) x) := by
  have ha := four_allowed d p.left (graph_partner d p.left) p.right (graph_partner d p.right)
    p.un ((fieldJ_norm u).trans p.un) p.vn ((fieldJ_norm v).trans p.vn)
  have ht : Tendsto (fun t : ℝ => Z.D.det.re * (zeroCost D B d.A^4*(n:ℝ)⁻¹^8*t))
      (𝓝[>] (price Z u v (wordRadius d D s) x))
      (𝓝 (Z.D.det.re * (zeroCost D B d.A^4*(n:ℝ)⁻¹^8*price Z u v (wordRadius d D s) x))) :=
    ((show Continuous (fun t : ℝ => Z.D.det.re * (zeroCost D B d.A^4*(n:ℝ)⁻¹^8*t))
      by fun_prop).tendsto _).mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with t ht'
  obtain ⟨P,w,hw⟩ := near_price o p l ne x (show price Z u v (wordRadius d D s) x < t from ht')
  have b := wordRead_estimate hr h g₀ q o (fourColumns u v) ha rfl P
  rw [oriented_sum o p l ne,w] at b
  exact b.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw.le
    (by positivity)) (determinant_nonnegative o))

include o p l ne in
theorem measured_budget (hr : 0 ≤ D) (h : loops (seam U) (D*(n:ℝ)⁻¹^2))
    (g₀ : ready s B n K) (q : U ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4)) (x : State n)
    (w : price Z u v (wordRadius d D s) x ≤ (e*(14*leadingBudget d D s L^2))*(n:ℝ)^8) :
    ‖⟪plusKet n,x⟫_ℂ‖ ≤ Z.D.det.re * (remainderBudget d D s L * e) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  refine (measure_price o p l ne hr h g₀ q x).trans
    (mul_le_mul_of_nonneg_left ?_ (determinant_nonnegative o))
  refine (mul_le_mul_of_nonneg_left w (by positivity :
    0 ≤ zeroCost D B d.A^4*(n:ℝ)⁻¹^8)).trans_eq ?_
  unfold remainderBudget
  field_simp
  ring

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.vector_budget
#print axioms XuGap.MagneticGrid.Centered.measure_price
#print axioms XuGap.MagneticGrid.Centered.measured_budget
