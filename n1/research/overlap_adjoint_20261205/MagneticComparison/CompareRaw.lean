import CompareReturn

/-!
# Raw creation through the graph, with one missing-column estimate per removal
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {x y f g u v w : Fields n}

variable [NeZero n] {U : Config n} {B D : ℝ} {s : Selection} {K : ℕ}
variable {d : Band U B} {T : BandSlope d} {Z : Reading d m}
variable {l : List (Fields n)} {a : State n} {b : ℝ} {j : ℕ}

theorem raw_transport (T : BandSlope d) {f g : State n}
    (a : Transported T.X f g) (z : Fields n) :
    Transported T.X (insertField z f) (insertField (z-T.X z) g) := by
  have t := a.push (z-T.X z)
  rwa [(T.inverse _).2] at t

theorem raw_missing (T : BandSlope d) (z : Fields n) (r : u ∈ missing d.F) :
    ⟪u,z-T.X z⟫_ℂ = ⟪u,z⟫_ℂ := by
  rw [inner_sub_right,((physicalPlus n).mem_orthogonal _).mp (T.lower _) _ r.2,sub_zero]

theorem raw_norm (p : 0 ≤ D) (h : loops (seam U) (D*(n:ℝ)⁻¹^2))
    (g : ready s B n K) (d : Band U B) (q : U ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4))
    (T : BandSlope d) (z : Fields n) (a : slotSum z = 1) :
    ‖z-T.X z‖ ≤ wholeLetter d D s := by
  have c := (complementCost_pos p s).le
  apply self_inner_test _ (zero_le_one.trans (letterCost_one d.ha c))
  rw [inner_sub_left,←LinearMap.adjoint_inner_right,←inner_sub_right]
  let v := z-T.X z
  have r (i : Slot n) : ‖flatten n (v-LinearMap.adjoint T.X v) i‖ ≤
      (1+complementCost D s)*‖v‖ := by
    rw [map_sub,Pi.sub_apply,add_mul,one_mul]
    exact (norm_sub_le _ _).trans (add_le_add (slot_field _ _)
      ((slot_site _ _).trans (slope_point p h g d q T v i.1).2))
  refine (slot_bound z _ r).trans ?_
  rw [a]
  unfold letterCost
  rw [one_mul,mul_assoc]
  exact le_mul_of_one_le_left (mul_nonneg (add_nonneg zero_le_one c) (norm_nonneg _))
    (le_add_of_nonneg_right d.ha)

theorem raw_small (p : 0 ≤ D) (h : loops (seam U) (D*(n:ℝ)⁻¹^2))
    (g : ready s B n K) (d : Band U B) (T : BandSlope d) (z : Fields n)
    (a : slotSum z = 1) (u : Fields n) (r : u ∈ missing d.F) (t : ‖u‖ = 1) :
    ‖⟪u,z-T.X z⟫_ℂ‖ ≤ smallLetter d D := by
  rw [raw_missing T z r,norm_inner_symm]
  refine (slot_bound z _ (fun i => (slot_site u i).trans
    (point_missing (size_eight g) p h d u r i.1))).trans ?_
  rw [a,t,one_mul,mul_one]
  unfold smallLetter zeroCost
  rw [mul_assoc (1+d.A)]
  have y := d.ha
  have b := graph_price_nonneg d
  have q := pointCost_pos p
  exact le_mul_of_one_le_left (by positivity) (by linarith)

theorem raw_strip {e C : ℝ} {z : Fields n} (p : 0 ≤ e) (c : 0 ≤ C)
    (u : ‖z‖ ≤ C) (v : ∀ x ∈ missing d.F, ‖x‖ = 1 → ‖⟪x,z⟫_ℂ‖ ≤ e)
    (r : stripBound d j e b a) (hb : 0 ≤ b) :
    stripBound d j e ((C+j)*b) (insertField z a) := by
  intro l q t
  suffices ‖strip l (insertField z a)‖ ≤ e^l.length*((C+l.length)*b) by
    exact this.trans (by gcongr)
  induction l generalizing a b j with
  | nil =>
    have m : ‖a‖ ≤ b := by simpa using r [] q t
    simpa using (insert_norm z a).trans (mul_le_mul u m (norm_nonneg _) c)
  | cons x l ih =>
    have x₀ := t x List.mem_cons_self
    have t₁ : allowed d l := fun y hy => t y (List.mem_cons_of_mem _ hy)
    rw [List.length_cons] at q
    have i := ih (r.step x x₀ _ q) (mul_nonneg p hb) le_rfl t₁
    have k := v x x₀.1 x₀.2
    have m := r l (by omega) t₁
    rw [strip_cons,erase_insert,map_sub,map_smul,List.length_cons,pow_succ,Nat.cast_succ]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul]
    exact (add_le_add (mul_le_mul k m (norm_nonneg _) p) i).trans_eq (by ring)

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.raw_transport
#print axioms XuGap.MagneticGrid.Centered.raw_missing
#print axioms XuGap.MagneticGrid.Centered.raw_norm
#print axioms XuGap.MagneticGrid.Centered.raw_small
#print axioms XuGap.MagneticGrid.Centered.raw_strip

/-!
# The exact leading minor for two unprojected terminal rows
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {x y f g u v w : Fields n}

variable [NeZero n] {U : Config n} {B D : ℝ} {s : Selection} {K : ℕ}
variable {d : Band U B} {T : BandSlope d} {Z : Reading d m}
variable {l : List (Fields n)} {a : State n} {b : ℝ} {j : ℕ}

def pairRead (i j : RootColor n) (a : State n) :=
  ⟪plusKet n,plusPair i (plusPair j a)⟫_ℂ

def rawPair (T : BandSlope d) (i : RootColor n) (a : State n) :=
  insertField (fieldUnit i 0-T.X (fieldUnit i 0))
    (insertField (fieldUnit i 1-T.X (fieldUnit i 1)) a)

theorem read_factor (o : Ordered Z) (p : PairedRead d.F u v) (len : m+4 = 6*n^4)
    (ne : Z.D.det ≠ 0) (T : BandSlope d) (i j : RootColor n) (w : List (Source n)) :
    pairRead i j (letters (initialLetter d) w (oriented Z u v)) =
      Z.D.det * ⟪filled (columns Z.R),strip (fourColumns u v)
        (rawPair T i (rawPair T j (letters (finalLetter T) w (filled (columns Z.R)))))⟫_ℂ := by
  have tr := transport_letters T (graph_transport Z T) w
  have a := raw_transport T (raw_transport T (raw_transport T (raw_transport T tr
    (fieldUnit j 1)) (fieldUnit j 0)) (fieldUnit i 1)) (fieldUnit i 0)
  have h : ∀ z ∈ fourColumns u v ++ columns Z.R, z ∈ physicalPlus n := by
    intro z hz
    rcases List.mem_append.mp hz with r|r
    · exact ((four_allowed d p.left (graph_partner d p.left) p.right
        (graph_partner d p.right) p.un ((fieldJ_norm u).trans p.un)
          p.vn ((fieldJ_norm v).trans p.vn)) z r).1.2
    exact right_plus o _ r
  have k := a.bra _ (fun z hz y => ((physicalPlus n).mem_orthogonal _).mp
    (T.lower y) z (h z hz))
  conv_rhs at k => rw [strip_inner]
  rw [(end_line o p len ne).1,inner_smul_left,starRingEnd_self_apply] at k
  simp only [map_smul,inner_smul_right] at k
  simp only [pairRead,plusPair,oriented,rawPair,map_smul,inner_smul_right]
  exact k

theorem raw_minors (T : BandSlope d) (p : u ∈ missing d.F) (a : v ∈ missing d.F)
    (b : w ∈ missing d.F) (c : x ∈ missing d.F) (i j : RootColor n) :
    fourMinors u v w x (fieldUnit i 0-T.X (fieldUnit i 0)) (fieldUnit i 1-T.X (fieldUnit i 1))
      (fieldUnit j 0-T.X (fieldUnit j 0)) (fieldUnit j 1-T.X (fieldUnit j 1)) =
    fourMinors u v w x (fieldUnit i 0) (fieldUnit i 1) (fieldUnit j 0) (fieldUnit j 1) := by
  simp only [fourMinors,minorPair,fun z => raw_missing T z p,fun z => raw_missing T z a,
    fun z => raw_missing T z b,fun z => raw_missing T z c]

theorem read_leading (o : Ordered Z) (p : PairedRead d.F u v) (len : m+4 = 6*n^4)
    (ne : Z.D.det ≠ 0) (T : BandSlope d) (i j : RootColor n) :
    pairRead i j (oriented Z u v) = Z.D.det *
      fourMinors u (gridJ physicalJ u) v (gridJ physicalJ v)
        (fieldUnit i 0) (fieldUnit i 1) (fieldUnit j 0) (fieldUnit j 1) := by
  have k := empty_column (missing d.F) (columns Z.R) (right_clear ne)
  have y := read_factor o p len ne T i j []
  simp only [letters,LinearMap.id_apply,rawPair,fourColumns] at y
  rw [y,strip_four (k _ p.left) (k _ (graph_partner d p.left))
    (k _ p.right) (k _ (graph_partner d p.right)),raw_minors T p.left
      (graph_partner d p.left) p.right (graph_partner d p.right),inner_smul_right,
    inner_self_eq_norm_sq_to_K,right_filled o]
  simp

theorem weighted_leading (o : Ordered Z) (p : PairedRead d.F u v) (len : m+4 = 6*n^4)
    (ne : Z.D.det ≠ 0) (T : BandSlope d) (f g : Site n → ℝ) :
    (∑ i : RootColor n, ∑ j : RootColor n, f i.1 * g j.1 *
        (pairRead i j (oriented Z u v)).re) = Z.D.det.re *
      (slotPair f g (asSite u) (asSite (gridJ physicalJ u))
        (asSite v) (asSite (gridJ physicalJ v))).re := by
  rw [←creation_exact _ _ p.left.2 p.right.2,←pair_sum]
  have z : Z.D.det.im = 0 := by rw [reading_sign Z o,Complex.ofReal_im]
  simp only [read_leading o p len ne T,Complex.re_sum,←Complex.ofReal_mul,Complex.re_ofReal_mul,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,z,zero_mul,sub_zero,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.read_factor
#print axioms XuGap.MagneticGrid.Centered.raw_minors
#print axioms XuGap.MagneticGrid.Centered.read_leading
#print axioms XuGap.MagneticGrid.Centered.weighted_leading

/-!
# The unmarked word estimate controls the actual four raw insertions
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {u v : Fields n}

variable [NeZero n] {U : Config n} {B D : ℝ} {s : Selection} {K : ℕ}
variable {d : Band U B} {T : BandSlope d} {Z : Reading d m}
variable {l : List (Fields n)} {a : State n} {b : ℝ} {j : ℕ}
variable (hd : 0 ≤ D) (h : loops (seam U) (D*(n:ℝ)⁻¹^2))
    (g : ready s B n K) (q : U ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4))
variable (o : Ordered Z) (p : PairedRead d.F u v) (len : m+4 = 6*n^4)
    (ne : Z.D.det ≠ 0)

open Filter Topology

include hd h g q in
theorem raw_step (T : BandSlope d) (i : RootColor n)
    (r : stripBound d 4 (smallLetter d D) b a) (hb : 0 ≤ b) :
    stripBound d 4 (smallLetter d D) (wordRadius d D s^2*b) (rawPair T i a) := by
  have z := actual_costs hd h g d q T
  have t (k : Fin 4) {b : ℝ} {a : State n} (r : stripBound d 4 (smallLetter d D) b a)
      (hb : 0 ≤ b) : stripBound d 4 (smallLetter d D) (wordRadius d D s*b)
      (insertField (fieldUnit i k - T.X (fieldUnit i k)) a) := by
    simpa only [wordRadius,Nat.cast_ofNat] using raw_strip z.1 z.2.1
      (raw_norm hd h g d q T _ (fieldUnit_slot i k))
      (raw_small hd h g d T _ (fieldUnit_slot i k)) r hb
  rw [sq,mul_assoc]
  exact t 0 (t 1 r hb) (mul_nonneg (wordRadius_nonneg hd d s) hb)

include hd h g q o p len ne in
theorem raw_word (i j : RootColor n) (w : List (Source n)) :
    ‖pairRead i j (letters (initialLetter d) w (oriented Z u v))‖ ≤
      Z.D.det.re * (zeroCost D B d.A^4 * (n:ℝ)⁻¹^8 * wordRadius d D s^4 *
        (wordRadius d D s^w.length * wordSize w)) := by
  obtain ⟨T⟩ := band_slope g d q
  rw [read_factor o p len ne T,norm_mul,reading_sign Z o,Complex.ofReal_re,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans ?_) (norm_nonneg _)
  rw [right_filled o,one_mul]
  have r := strip_all T _ (right_filled o) (right_clear ne) (actual_costs hd h g d q T) 4 w
  have b := wordSize_nonneg w
  have c := wordRadius_nonneg hd d s
  simp only [Nat.cast_ofNat] at r
  have a := raw_step hd h g q T j r (mul_nonneg (pow_nonneg c _) b)
  have e := raw_step hd h g q T i a (by unfold wordRadius at *; positivity)
  have al := four_allowed d p.left (graph_partner d p.left) p.right (graph_partner d p.right)
    p.un ((fieldJ_norm u).trans p.un) p.vn ((fieldJ_norm v).trans p.vn)
  refine (e (fourColumns u v) le_rfl al).trans_eq ?_
  rw [show (fourColumns u v).length = 4 by rfl]
  unfold smallLetter wordRadius
  ring

include hd h g q o p len ne in
theorem raw_sum (i j : RootColor n) (P : WordSum n) :
    ‖pairRead i j (plainAction (initialLetter d) P (oriented Z u v))‖ ≤ Z.D.det.re *
      (zeroCost D B d.A^4 * (n:ℝ)⁻¹^8 * wordRadius d D s^4 * wordCost (wordRadius d D s) P) := by
  induction P with
  | nil => simp [plainAction,wordCost,pairRead,plusPair]
  | cons z P ih =>
    have y (x y : State n) : pairRead i j (z.1 • x+y) =
        z.1 * pairRead i j x + pairRead i j y := by
      simp only [pairRead,plusPair,map_add,map_smul,inner_add_right,inner_smul_right]
    change ‖pairRead i j (z.1 • letters (initialLetter d) z.2 (oriented Z u v) +
        plainAction (initialLetter d) P (oriented Z u v))‖ ≤
      _ * (_ * (wordWeight (wordRadius d D s) z + wordCost (wordRadius d D s) P))
    rw [y,mul_add,mul_add]
    refine (norm_add_le _ _).trans (add_le_add ?_ ih)
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left (raw_word hd h g q o p len ne i j z.2)
      (norm_nonneg _)).trans_eq ?_
    unfold wordWeight
    ring

include hd h g q o p len ne in
theorem raw_price (i j : RootColor n) (a : State n) :
    ‖pairRead i j a‖ ≤ Z.D.det.re * (zeroCost D B d.A^4 * (n:ℝ)⁻¹^8 * wordRadius d D s^4 *
      price Z u v (wordRadius d D s) a) := by
  let c := zeroCost D B d.A^4 * (n:ℝ)⁻¹^8 * wordRadius d D s^4
  have e : 0 ≤ c := by unfold c; positivity
  let y := price Z u v (wordRadius d D s) a
  have t : Tendsto (fun t : ℝ => Z.D.det.re * (c*t)) (𝓝[>] y) (𝓝 (Z.D.det.re * (c*y))) :=
    ((show Continuous (fun t : ℝ => Z.D.det.re * (c*t)) by fun_prop).tendsto _).mono_left
      nhdsWithin_le_nhds
  apply ge_of_tendsto t
  filter_upwards [self_mem_nhdsWithin] with r hr
  obtain ⟨P,w,hw⟩ := near_price o p len ne a (show price Z u v (wordRadius d D s) a < r from hr)
  have m := raw_sum hd h g q o p len ne i j P
  rw [w] at m
  exact m.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw.le e)
    (determinant_nonnegative o))

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.raw_step
#print axioms XuGap.MagneticGrid.Centered.raw_word
#print axioms XuGap.MagneticGrid.Centered.raw_sum
#print axioms XuGap.MagneticGrid.Centered.raw_price
