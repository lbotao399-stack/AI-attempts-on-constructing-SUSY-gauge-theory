import CompareRaw

/-!
# An interior pair from exact positivity and the total two-pair mass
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

def pointRow (i : RootColor n) (j : RootColor n) : ℝ := if j = i then 1 else 0

omit [NeZero n] in
theorem point_field (i : RootColor n) (k : Fin 4) : waveField (pointRow i) k = fieldUnit i k := by
  simp [waveField,pointRow,ite_smul]

omit [NeZero n] in
theorem point_signal (i j : RootColor n) (y : State n) :
    signal (pointRow i) (pointRow j) y = (pairRead i j y).re := by
  rw [signal,point_field,point_field,response,createPair,createPair,unit_pair,unit_pair]
  rfl

theorem leading_nn (o : Ordered Z) (p : PairedRead d.F u v) (len : m+4 = 6*n^4)
    (ne : Z.D.det ≠ 0) (i j : RootColor n) :
    0 ≤ (pairRead i j (oriented Z u v)).re := by
  obtain ⟨_,a,h⟩ := plus_choice n
  obtain ⟨_,⟨b⟩⟩ := roster_exists (occupied d.F) (by
    rw [(band_graph d).2.1]
    rintro _ ⟨z,rfl⟩
    exact ⟨gridJ physicalJ z,d.transport z⟩)
  rw [canonical o p len ne b,pairRead,h]
  simp only [plusPair,map_smul,inner_smul_right,Complex.re_ofReal_mul]
  have t := response_nn a b (fieldUnit i 0) (fieldUnit j 0)
  rw [response,createPair,createPair,unit_pair,unit_pair] at t
  exact mul_nonneg (norm_nonneg _) t

theorem leading_total (o : Ordered Z) (p : PairedRead d.F u v) (len : m+4 = 6*n^4)
    (ne : Z.D.det ≠ 0) (T : BandSlope d) :
    (∑ i : RootColor n, ∑ j : RootColor n, (pairRead i j (oriented Z u v)).re) =
      Z.D.det.re * 2 := by
  simpa [slot_one p.un p.vn p.uv p.uj] using weighted_leading o p len ne T 1 1

theorem large_entry {M δ : ℝ} (f g : Site n → ℝ) (A : RootColor n → RootColor n → ℝ)
    (p : 0 < δ) (u : 0 ≤ M) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1)
    (positive : ∀ i j, 0 ≤ A i j) (total : (∑ i, ∑ j, A i j) = M * 2)
    (high : M * (4*δ) < ∑ i, ∑ j, f i.1 * g j.1 * A i j) :
    ∃ i j, δ ≤ f i.1 ∧ δ ≤ g j.1 ∧ M * ((n:ℝ)⁻¹^8 * (δ/7)) < A i j := by
  by_contra! e
  let z := M * ((n:ℝ)⁻¹^8 * (δ/7))
  have hz : 0 ≤ z := by unfold z; positivity
  have h (i j) : f i.1 * g j.1 * A i j ≤ δ * A i j + z := by
    have w := positive i j
    rcases le_or_gt δ (f i.1) with r | r
    · rcases le_or_gt δ (g j.1) with s | s
      · exact (mul_le_of_le_one_left w (mul_le_one₀ (hf _).2 (hg _).1 (hg _).2)).trans
          ((e i j r s).trans (le_add_of_nonneg_left (mul_nonneg p.le w)))
      exact (mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (hg _).1 (hf _).2).trans
        s.le) w).trans (le_add_of_nonneg_right hz)
    exact (mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (hf _).1 (hg _).2).trans
      r.le) w).trans (le_add_of_nonneg_right hz)
  have v := high.trans_le (sum_le_sum fun i _ => sum_le_sum fun j _ => h i j)
  simp only [sum_add_distrib,←Finset.mul_sum,total] at v
  have c : (∑ _i : RootColor n, ∑ _j : RootColor n, z) = 9*M*δ/7 := by
    have k : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
    simp [z,RootColor,Site,Fintype.card_prod]
    field_simp
    ring
  rw [c] at v
  nlinarith only [v,mul_nonneg u p.le]

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.point_field
#print axioms XuGap.MagneticGrid.Centered.point_signal
#print axioms XuGap.MagneticGrid.Centered.leading_nn
#print axioms XuGap.MagneticGrid.Centered.leading_total
#print axioms XuGap.MagneticGrid.Centered.large_entry

/-!
# Detection of two separated color lines using only the unmarked budget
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
variable (hd : 0 ≤ D) (h : loops (seam U) (D*(n:ℝ)⁻¹^2))
    (g₀ : ready s B n K) (q : U ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4))
variable (o : Ordered Z) (p : PairedRead d.F u v) (len : m+4 = 6*n^4)
    (ne : Z.D.det ≠ 0)


theorem radius_paid (hd : 0 ≤ D) (d : Band U B) (s : Selection) :
    wordRadius d D s^4 + 2 ≤ leadingBudget d D s localStencil ^ 2 := by
  have y : 1 ≤ wordRadius d D s := by
    unfold wordRadius wholeLetter
    linarith only [letterCost_one d.ha (complementCost_pos hd s).le]
  unfold leadingBudget
  rw [local_mass]
  nlinarith only [one_le_pow₀ y (n:=2),sq_nonneg (wordRadius d D s ^ 2)]

theorem both_paid {e δ : ℝ} (hd : 0 ≤ D) (he : 0 ≤ e)
    (cap : remainderBudget d D s localStencil * e ≤ δ) :
    zeroCost D B d.A^4 * (n:ℝ)⁻¹^8 * wordRadius d D s^4 * (2*e) +
      2*(zeroCost D B d.A^4 * (n:ℝ)⁻¹^8 * (2*e)) ≤ (n:ℝ)⁻¹^8 * (δ/7) := by
  have r := mul_le_mul_of_nonneg_left (radius_paid hd d s)
    (by positivity : 0 ≤ zeroCost D B d.A^4 * (2*e))
  unfold remainderBudget at cap
  have t : zeroCost D B d.A^4 * (2*e) * (wordRadius d D s^4+2) ≤ δ/7 := by
    linarith only [r,cap]
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ (n:ℝ)⁻¹^8))

include hd h g₀ q o p len ne in
theorem entry_paid {e δ : ℝ} (he : 0 ≤ e)
    (cap : remainderBudget d D s localStencil * e ≤ δ)
    (x : State n) (cost : price Z u v (wordRadius d D s) (x-oriented Z u v) ≤ 2*e)
    (i j : RootColor n) :
    (pairRead i j (oriented Z u v)).re - (pairRead i j x).re +
      2*(⟪plusKet n,x⟫_ℂ).re ≤ Z.D.det.re * ((n:ℝ)⁻¹^8 * (δ/7)) := by
  have a := (raw_price hd h g₀ q o p len ne i j (x-oriented Z u v)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left cost (by positivity))
      (determinant_nonnegative o))
  have r : pairRead i j (x-oriented Z u v) = pairRead i j x - pairRead i j (oriented Z u v) := by
    simp only [pairRead,plusPair,map_sub,inner_sub_right]
  rw [r,norm_sub_rev] at a
  have t := (Complex.re_le_norm _).trans a
  rw [Complex.sub_re] at t
  have b := (Complex.re_le_norm _).trans (vacuum_measure o p len ne hd h g₀ q x cost)
  refine (add_le_add t (mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ) ≤ 2))).trans ?_
  rw [mul_left_comm (2:ℝ),←mul_add]
  exact mul_le_mul_of_nonneg_left (both_paid hd he cap) (determinant_nonnegative o)

include hd h g₀ q o p len ne in
theorem detect {e δ : ℝ} (he : 0 ≤ e) (pos : 0 < δ)
    (cap : remainderBudget d D s localStencil * e ≤ δ)
    (f g : Site n → ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1)
    (high : 4*δ < (slotPair f g (asSite u) (asSite (gridJ physicalJ u))
      (asSite v) (asSite (gridJ physicalJ v))).re)
    (x : State n) (cost : price Z u v (wordRadius d D s) (x-oriented Z u v) ≤ 2*e) :
    ∃ i j : RootColor n, δ ≤ f i.1 ∧ δ ≤ g j.1 ∧
      2*(⟪plusKet n,x⟫_ℂ).re < signal (pointRow i) (pointRow j) x := by
  obtain ⟨T⟩ := band_slope g₀ d q
  have a : 0 < Z.D.det.re := by
    rw [reading_sign Z o,Complex.ofReal_re]
    exact norm_pos_iff.mpr ne
  obtain ⟨i,j,r,t,b⟩ := large_entry f g (fun i j => (pairRead i j (oriented Z u v)).re)
    pos a.le hf hg (leading_nn o p len ne) (leading_total o p len ne T)
    ((mul_lt_mul_of_pos_left high a).trans_eq (weighted_leading o p len ne T f g).symm)
  refine ⟨i,j,r,t,?_⟩
  rw [point_signal]
  linarith only [b,entry_paid hd h g₀ q o p len ne he cap x cost i j]

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.radius_paid
#print axioms XuGap.MagneticGrid.Centered.both_paid
#print axioms XuGap.MagneticGrid.Centered.entry_paid
#print axioms XuGap.MagneticGrid.Centered.detect

/-!
# The original unmarked vector at one point of the magnetic chart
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

open MeasureTheory Filter Topology
open scoped ENNReal
variable {S : MagneticScales} {b : Micro S}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
local instance (b : Micro S) : NeZero b.side := ⟨(micro_side b).ne'⟩
variable [NeZero m] {a : 2 < m} {i j : FlatSite m} {C D : ℝ}
variable {t : PrimaryHistory} {σ : HistoryScale}
variable {p : PatchChoice} {R J r e y : ℝ}
variable {v₀ : Chosen p S σ.provider.ceiling σ.provider.a r J R e}
variable {U : Config S.n} {h : TaylorHistory t σ} {side : t.side t.depth = S.n}

def unmarkedAt (h : TaylorHistory t σ) (side : t.side t.depth = S.n)
    (v₀ : Chosen p S σ.provider.ceiling σ.provider.a r J R e)
    (q : U ∈ patch (center v₀.terminal) ((S.n:ℝ)⁻¹^4)) (vac : State S.n) : Prop :=
  ∃ k : ℕ, let F := v₀.band q k (t.connected h.estimates side)
    ∃ l, ∃ T : Reading F l, Nonempty (Ordered T) ∧ ∃ u y, PairedRead F.F u y ∧
      ∃ (x : ℝ) (X : State S.n), vac = (Real.exp x:ℂ) • X ∧
        price T u y (wordRadius F p.D p.s) (X-oriented T u y) ≤ 2*e

theorem common_unmarked {q : U ∈ patch (center v₀.terminal) ((S.n:ℝ)⁻¹^4)}
    {vac mark : State S.n} (c : commonChart h side v₀ a i j q vac mark) :
    unmarkedAt h side v₀ q vac := by
  obtain ⟨k,_,x,_,_,_,l,T,o,u,y,pair,X,_,hx,_,cost⟩ := c
  exact ⟨k,l,T,o,u,y,pair,x,X,hx,cost.1⟩

theorem price_from_unmarked {q : U ∈ patch (center v₀.terminal) ((S.n:ℝ)⁻¹^4)}
    (k l : ℕ) (T : Reading (v₀.band q k (t.connected h.estimates side)) l)
    (o : Ordered T) (u y : Fields S.n)
    (pair : PairedRead (v₀.band q k (t.connected h.estimates side)).F u y)
    (P : WordSum S.n) (c : wordCost
      (wordRadius (v₀.band q k (t.connected h.estimates side)) p.D p.s) P ≤ e)
    (x : ℝ) (vac : State S.n)
    (eq : Tendsto (fun j => (Real.exp x:ℂ) • plainAction
      (initialLetter (v₀.band q k (t.connected h.estimates side)))
      (wordUnit S.n ++ extraSeries P j) (oriented T u y)) atTop (𝓝 vac)) :
    unmarkedAt h side v₀ q vac := by
  let F := v₀.band q k (t.connected h.estimates side)
  obtain ⟨_,size,_,inj,_⟩ := native_pair p.s v₀.terminal.timed F q
  rw [reading_size F T] at size
  obtain ⟨X,hx,bx⟩ := vacuum_budget o pair size (injective_det T inj)
    (wordRadius_nonneg p.p.le F p.s) P c v₀.length.2.1
  exact ⟨k,l,T,⟨o⟩,u,y,pair,x,X,tendsto_nhds_unique eq (hx.const_smul _),bx⟩

def inside (m : ℕ) := (m:ℝ)⁻¹^8 / 8

theorem inside_pos (m : ℕ) [NeZero m] : 0 < inside m := by
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  unfold inside
  positivity

theorem unmarkedAt.lines {q : U ∈ patch (center v₀.terminal) ((S.n:ℝ)⁻¹^4)}
    {vac : State S.n} (g : StableMesh (σ:=σ) v₀ a i j) (b : 3 ≤ J)
    (c : unmarkedAt h side v₀ q vac) :
    ∃ k l : RootColor S.n, inside m ≤ sampleProfile i S.n k.1 ∧
      inside m ≤ sampleProfile j S.n l.1 ∧
      2*(⟪plusKet S.n,vac⟫_ℂ).re < signal (pointRow k) (pointRow l) vac := by
  obtain ⟨k,l,T,⟨o⟩,u,y,pair,x,X,rfl,cost⟩ := c
  let rows := t.connected h.estimates side
  let F := v₀.band q k rows
  obtain ⟨_,size,_,inj,_⟩ := native_pair p.s v₀.terminal.timed F q
  rw [reading_size F T] at size
  have proj := (chosen_projection v₀ q k rows).1
  have cap := (mul_le_mul_of_nonneg_right
    (remainder_cap F p.D p.s proj (local_mass.trans_le b)) v₀.length.1).trans g.remainder
  have s := (g.every t side h k U q).2 u y pair 0 (by rw [norm_zero]; positivity)
  rw [add_zero] at s
  have r : 4*inside m < (modeRead (meshBox a i) (meshBox a j) u y).re := by
    unfold inside
    linarith only [s]
  obtain ⟨k₀,l₀,hk,hl,scale⟩ := detect p.p.le (p.loops _ U q) v₀.terminal.timed q o pair
    size (injective_det T inj) v₀.length.1 (inside_pos m) cap (sampleProfile i S.n)
    (sampleProfile j S.n) (fun x => mesh_unit a i (unitSite x))
      (fun x => mesh_unit a j (unitSite x)) r X cost
  refine ⟨k₀,l₀,hk,hl,?_⟩
  simp only [signal,response,createPair,map_smul,inner_smul_right,Complex.re_ofReal_mul]
  rw [mul_left_comm (2:ℝ)]
  exact mul_lt_mul_of_pos_left scale (Real.exp_pos _)

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.common_unmarked
#print axioms XuGap.MagneticGrid.Centered.price_from_unmarked
#print axioms XuGap.MagneticGrid.Centered.inside_pos
#print axioms XuGap.MagneticGrid.Centered.unmarkedAt.lines
