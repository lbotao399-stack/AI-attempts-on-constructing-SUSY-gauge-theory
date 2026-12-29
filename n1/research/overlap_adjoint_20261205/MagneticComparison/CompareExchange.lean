import ComparePair

/-!
# Changing two paired rows with only one changed row in each error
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

theorem exchange (a : Roster (physicalPlus n) m) (b : Roster P k)
    (h : 0 < response a.ket b.ket x y) (f g : Fields n) :
    response a.ket b.ket x y * response a.ket b.ket f g ≤
      2 * (response a.ket b.ket f x * response a.ket b.ket g y +
        response a.ket b.ket f y * response a.ket b.ket g x) := by
  obtain ⟨c,d,r,s,u,hu,v,hv,rfl⟩ := paired_resolve a b h f
  let p := c • x + d • gridJ physicalJ x
  let q := r • y + s • gridJ physicalJ y
  have px : response a.ket b.ket p x = 0 := by rw [response_line,response_zero,mul_zero]
  have qy : response a.ket b.ket q y = 0 := by rw [response_line,response_zero,mul_zero]
  have y₁ : response a.ket b.ket (p+q) y = (‖c‖^2+‖d‖^2) * response a.ket b.ket x y := by
    rw [add_comm,response_null a b _ _ qy,response_line]
  have x₁ : response a.ket b.ket (p+q) x = (‖r‖^2+‖s‖^2) * response a.ket b.ket x y := by
    rw [response_null a b _ _ px,response_line,response_swap _ _ y x]
  rw [paired_null a b hu hv,paired_null a b hu hv,paired_null a b hu hv,x₁,y₁,
    response_swap _ _ g y,response_swap _ _ g x]
  refine (mul_le_mul_of_nonneg_left (response_add_le a b p q g) h.le).trans_eq ?_
  rw [response_line,response_line]
  ring

def mixed (l r : State n) (x y f : Fields n) :=
  response l r f x + response l r f y

theorem mixed_nn (a : Roster (physicalPlus n) m) (b : Roster P k) (x y f : Fields n) :
    0 ≤ mixed a.ket b.ket x y f :=
  add_nonneg (response_nn a b _ _) (response_nn a b _ _)

theorem small_exchange (a : Roster (physicalPlus n) m) (b : Roster P k)
    (h : 0 < response a.ket b.ket x y)
    (t : 8 * mixed a.ket b.ket x y f ≤ response a.ket b.ket x y) (g : Fields n) :
    4 * response a.ket b.ket f g ≤ mixed a.ket b.ket x y g := by
  apply le_of_mul_le_mul_left _ h
  have c := exchange a b h f g
  have d := mul_le_mul_of_nonneg_right t (mixed_nn a b x y g)
  have r := mul_nonneg (response_nn a b f x) (response_nn a b g x)
  have s := mul_nonneg (response_nn a b f y) (response_nn a b g y)
  unfold mixed at *
  linarith only [c,d,r,s]

theorem two_rows (a : Roster (physicalPlus n) m) (b : Roster P k)
    (x y u v : Fields n) :
    response a.ket b.ket x y ≤ 4 * response a.ket b.ket u v +
       10 * (mixed a.ket b.ket x y (x-u) + mixed a.ket b.ket x y (y-v)) := by
  have tx := mixed_nn a b x y (x-u)
  have ty := mixed_nn a b x y (y-v)
  have p := response_nn a b u v
  by_cases c : 8 * mixed a.ket b.ket x y (x-u) < response a.ket b.ket x y
  · have h := (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) tx).trans_lt c
    have d := small_exchange a b h c.le (y-v)
    have r := response_change a b x u y
    have s := response_change a b y v u
    rw [response_swap _ _ y u,response_swap _ _ v u] at s
    have j := response_add_le a b (u-x) x (y-v)
    rw [sub_add_cancel,response_swap _ _ x (y-v),response_swap _ _ u (y-v),
      show u-x = (-1:ℂ) • (x-u) + (0:ℂ) • gridJ physicalJ (x-u) by simp,
      response_line] at j
    norm_num at j
    unfold mixed at *
    linarith only [d,r,s,j,response_nn a b (x-u) x,response_nn a b (x-u) y,
      response_nn a b (y-v) y]
  · linarith only [le_of_not_gt c,tx,ty,p]

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.exchange
#print axioms XuGap.MagneticGrid.Centered.mixed_nn
#print axioms XuGap.MagneticGrid.Centered.small_exchange
#print axioms XuGap.MagneticGrid.Centered.two_rows

/-!
# Weighted trace domination with both spin components on the same color line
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

theorem response_sum (a : Roster (physicalPlus n) m) (b : Roster P k)
    {ι : Type*} (s : Finset ι) (z : ι → Fields n) (y : Fields n) :
    √(response a.ket b.ket (∑ i ∈ s, z i) y) ≤
      ∑ i ∈ s, √(response a.ket b.ket (z i) y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h : response a.ket b.ket 0 y = 0 := by
      simpa using response_line a.ket b.ket y y 0 0
    simp [h]
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (response_triangle a b (z i) (∑ j ∈ s, z j) y).trans (add_le_add le_rfl ih)

def localized (f : Site n → ℝ) (C : ℝ) (x : Fields n) : Prop :=
  ∃ (c d : RootColor n → ℂ) (p : RootColor n → ℝ),
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i) ≤ C ∧
    (∀ i, ‖c i‖^2 + ‖d i‖^2 ≤ p i * f i.1) ∧
    x = ∑ i, (c i • fieldUnit i 0 + d i • fieldUnit i 1)

variable {f₁ f₂ : Site n → ℝ} {C D : ℝ}

theorem localized.dominate (a : Roster (physicalPlus n) m) (b : Roster P k)
    (p : ∀ i, 0 ≤ f₁ i) (h : localized f₁ C x) (y : Fields n) :
    response a.ket b.ket x y ≤
    C * ∑ i : RootColor n, f₁ i.1 * response a.ket b.ket (fieldUnit i 0) y := by
  obtain ⟨c,d,mass,hn,cap,cost,rfl⟩ := h
  let z (i : RootColor n) := c i • fieldUnit i 0 + d i • fieldUnit i 1
  let r (i : RootColor n) := f₁ i.1 * response a.ket b.ket (fieldUnit i 0) y
  have hr (i) : 0 ≤ r i := mul_nonneg (p _) (response_nn a b _ _)
  have hi (i) : √(response a.ket b.ket (z i) y) ≤ √(mass i) * √(r i) := by
    rw [← Real.sqrt_mul (hn _)]
    apply Real.sqrt_le_sqrt
    unfold z r
    rw [←unit_pair,response_line,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (cost i) (response_nn _ _ _ _)
  have step := (response_sum a b univ z y).trans (sum_le_sum (fun i _ => hi i))
  have sq := (pow_le_pow_left₀ (Real.sqrt_nonneg _) step 2).trans
    (sum_mul_sq_le_sq_mul_sq univ (fun i => √(mass i)) (fun i => √(r i)))
  simp only [Real.sq_sqrt (response_nn a b _ _),Real.sq_sqrt (hn _),Real.sq_sqrt (hr _)] at sq
  exact sq.trans (mul_le_mul_of_nonneg_right cap (sum_nonneg fun i _ => hr i))

theorem response_sum_sites (a : Roster (physicalPlus n) m) (b : Roster P k)
    (f g : Site n → ℝ) (t : ℝ) :
    (barePair a.ket b.ket f g t).re =
    t^2 * ∑ i : RootColor n, ∑ j : RootColor n, f i.1 * g j.1 *
      response a.ket b.ket (fieldUnit i 0) (fieldUnit j 0) := by
  unfold barePair response createPair
  simp only [double_mass,unit_pair,←Complex.ofReal_pow,Complex.re_ofReal_mul,
    Complex.re_sum,←Complex.ofReal_mul,plusPair]

theorem two_localized (a : Roster (physicalPlus n) m) (b : Roster P k)
    (p : ∀ i, 0 ≤ f₁ i) (q : ∀ i, 0 ≤ f₂ i)
    (h : localized f₁ C x) (k' : localized f₂ D y) :
    response a.ket b.ket x y ≤ C * D * (barePair a.ket b.ket f₁ f₂ 1).re := by
  have hc : 0 ≤ C := by
    obtain ⟨_,_,_,z,r,_⟩ := h
    exact (sum_nonneg fun i _ => z i).trans r
  rw [response_sum_sites,one_pow,one_mul,mul_assoc,Finset.mul_sum]
  refine (localized.dominate a b p h y).trans (mul_le_mul_of_nonneg_left
    (sum_le_sum fun i _ => ?_) hc)
  rw [response_swap _ _ (fieldUnit i 0) y]
  refine (mul_le_mul_of_nonneg_left (localized.dominate a b q k' (fieldUnit i 0)) (p _)).trans_eq ?_
  rw [mul_left_comm,Finset.mul_sum (f:=fun j : RootColor n =>
    f₂ j.1 * response a.ket b.ket (fieldUnit j 0) (fieldUnit i 0))]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [response_swap _ _ (fieldUnit j 0),mul_assoc]

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.response_sum
#print axioms XuGap.MagneticGrid.Centered.localized.dominate
#print axioms XuGap.MagneticGrid.Centered.response_sum_sites
#print axioms XuGap.MagneticGrid.Centered.two_localized

/-!
# Two physical microscopic insertions with the original factor on each line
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

variable {φ ψ : Site n → ℝ} {C D c t : ℝ}

theorem localized.of_support (ht : 0 < t) {a b : RootColor n → ℂ}
    (sup : ∀ i, φ i.1 < t → a i = 0 ∧ b i = 0)
    (bound : (∑ i, (‖a i‖^2 + ‖b i‖^2)) ≤ C*t) :
    localized φ C (∑ i, (a i • fieldUnit i 0 + b i • fieldUnit i 1)) := by
  refine ⟨a,b,fun i => (‖a i‖^2+‖b i‖^2)/t, fun i => by positivity,?_,?_,rfl⟩
  · rw [← Finset.sum_div]
    exact (div_le_iff₀ ht).mpr bound
  · intro i
    rcases lt_or_ge (φ i.1) t with u|u
    · simp [(sup i u).1,(sup i u).2]
    exact le_trans (div_mul_cancel₀ _ ht.ne').symm.le
      (mul_le_mul_of_nonneg_left u (div_nonneg (by positivity) ht.le))

theorem localized.mono {E : ℝ} (h : localized φ C x) (e : C ≤ E) : localized φ E x := by
  obtain ⟨a,b,q,r,w,z⟩ := h
  exact ⟨a,b,q,r,w.trans e,z⟩

theorem localized.cap_nonneg (h : localized φ C x) : 0 ≤ C := by
  obtain ⟨_,_,_,p,r,_⟩ := h
  exact (sum_nonneg fun i _ => p i).trans r

def changes (l r : State n) (x y u v : Fields n) :=
  mixed l r x y (x-u) + mixed l r x y (y-v)

theorem changes_nn (a : Roster (physicalPlus n) m) (b : Roster P k) (x y u v : Fields n) :
    0 ≤ changes a.ket b.ket x y u v :=
  add_nonneg (mixed_nn a b _ _ _) (mixed_nn a b _ _ _)

theorem sources (a : Roster (physicalPlus n) m) (b : Roster P k)
    (p : ∀ i, 0 ≤ φ i) (q : ∀ i, 0 ≤ ψ i)
    (h : localized φ (C*c) u) (d : localized ψ (D*c) v) (x y : Fields n) :
    response a.ket b.ket x y ≤ 4*C*D*(barePair a.ket b.ket φ ψ c).re +
       10 * changes a.ket b.ket x y u v := by
  refine (two_rows a b x y u v).trans (add_le_add ?_ le_rfl)
  refine (mul_le_mul_of_nonneg_left (two_localized a b p q h d)
    (by norm_num : (0:ℝ) ≤ 4)).trans_eq ?_
  rw [response_sum_sites,response_sum_sites]
  ring

theorem sources_fine [NeZero n] (U : Config n)
    (p : ∀ i, 0 ≤ φ i) (q : ∀ i, 0 ≤ ψ i)
    (h : localized φ (C*c) u) (d : localized ψ (D*c) v) (x y : Fields n) :
    response (plusKet n) (fineKet U) x y ≤
      4*C*D*(barePair (plusKet n) (fineKet U) φ ψ c).re +
      10 * changes (plusKet n) (fineKet U) x y u v := by
  obtain ⟨_,a,ea⟩ := plus_choice n
  obtain ⟨_,b,eb⟩ := fine_choice U
  rw [ea,eb]
  exact sources a b p q h d x y

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.localized.of_support
#print axioms XuGap.MagneticGrid.Centered.localized.mono
#print axioms XuGap.MagneticGrid.Centered.localized.cap_nonneg
#print axioms XuGap.MagneticGrid.Centered.changes_nn
#print axioms XuGap.MagneticGrid.Centered.sources
#print axioms XuGap.MagneticGrid.Centered.sources_fine
