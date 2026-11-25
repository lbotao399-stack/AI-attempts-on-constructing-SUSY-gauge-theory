-- SPDX-License-Identifier: Apache-2.0
import YM.SharpGram.Prices.FirstFloor

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Sharp
open YM YM.Lattice YM.RG YM.Labels YM.Bid YM.Extra.Histories
open YM.MergeProof YM.SharpGram YM.OPE YM.OPE.Columns YM.Work.G08

/-- The October column price pays both directions on the nonunit part.
    The inverse estimate is independent of the engineering horizon. -/
theorem two_sided_core_step {G : Gauge} (hG : G.Simple) {d : ℕ} {F : Frame G d}
    {H : History G} {W : Worth} {m : ℕ} {x y : F.Coeff → F.Coeff}
    (hc : roomCost H.levels W) (hb : Bank W H.levels) (tri : Triangle H W m x y) (v : F.Coeff) :
    let s := (H.levels.params (m+1)).columns
    F.coeffSize (F.core (y v)) ≤ s * (((H.S.block m).val : ℝ)^(d-4) * F.coeffSize (F.core (x v))) ∧
    F.coeffSize (F.core (x v)) ≤ s * F.coeffSize (F.core (y v)) := by
  let L := H.S.block m
  let K := W.K (H.levels.clock.J (m+1))
  let s := (H.levels.params (m+1)).columns
  let u := F.core (x v)
  let w := F.core (y v)
  let e := barunit L
  let a := (L.val : ℝ)^(d-4)
  obtain ⟨T,_,price,err⟩ := tri.leads
  have hk : 1 ≤ K := W.prices _
  have hs : 1 ≤ s := (H.levels.params _).columns_ge
  have cost : 64*K^2 ≤ s := room hc _ _ (Nat.le_add_right ..)
  have large : 2*K ≤ s := by nlinarith only [cost,hk,sq_nonneg (K-1)]
  obtain ⟨he,he1,_⟩ := chargedWithin (m:=m) hc hb
  have small : 2*K*e ≤ 1 :=
    (le_mul_of_one_le_right (mul_nonneg (by linarith only [hk] : (0:ℝ) ≤ 2*K) he)
      (by linarith only [hs] : (1:ℝ) ≤ 1+s)).trans (ε_small (i:=m) hb).2
  have comm : F.core (T.leads L (x v)) = T.leads L u := by
    change F.core (T.map (vowel F L _)) = T.map (vowel F L _)
    rw [← T.core_comm,core_vowel]
  have residual := (size_core F _).trans (err v)
  change F.coeffSize (F.core (y v - T.leads L (x v))) ≤ e*F.coeffSize u at residual
  rw [map_sub,comm] at residual
  change F.coeffSize (w - T.leads L u) ≤ _ at residual
  have pu : 0 ≤ F.coeffSize u := size_nonneg ..
  have pw : 0 ≤ F.coeffSize w := size_nonneg ..
  have ha : 1 ≤ a := one_le_pow₀ (by exact_mod_cast L.property)
  have hu := (size_triangle F w (T.leads L u)).trans (add_le_add_right residual _)
  have hv := size_triangle F (T.leads L u) w
  rw [size_sub_rev] at hv
  have hw := hv.trans (add_le_add_right residual _)
  have fwd : F.coeffSize (T.leads L u) ≤ K * (a*F.coeffSize u) :=
    ((price (vowel F L u)).1).trans (mul_le_mul_of_nonneg_left (upToFirst F hG (x v) L) (zero_le_one.trans hk))
  have inv := (price (T.map (vowel F L u))).2
  rw [LinearEquiv.symm_apply_apply] at inv
  have back : F.coeffSize u ≤ K * (F.coeffSize w + e*F.coeffSize u) :=
    ((size_vowel F L u).1.trans inv).trans (mul_le_mul_of_nonneg_left hw (zero_le_one.trans hk))
  change F.coeffSize w ≤ s*(a*F.coeffSize u) ∧ F.coeffSize u ≤ s*F.coeffSize w
  constructor
  · have errPaid := mul_le_mul_of_nonneg_right (he1.trans ha) pu
    have hprice : K+1 ≤ s := by linarith only [large,hk]
    have total := mul_le_mul_of_nonneg_right hprice (mul_nonneg (zero_le_one.trans ha) pu)
    linarith only [hu,fwd,errPaid,total]
  · have absorbed := mul_le_mul_of_nonneg_right small pu
    have total := mul_le_mul_of_nonneg_right large pw
    linarith only [absorbed,back,total]

/-- Transport between arbitrary levels, retaining all column prices on the
    given interval and only the engineering powers above degree four. -/
theorem core_prices_interval {G : Gauge} (hG : G.Simple) {C : Family G} {W r D}
    (T : TableTickets C W r D) (d m n N p : ℕ) (x : C.label d)
    (hr : C.ref d ≤ m) (hm : m ≤ n) (hn : n ≤ N) :
    let q := fun k => coreQuota C d k N p x
    let J := juice C.path.levels
    J m * q m ≤ J n * ((C.S.a m/C.S.a n)^(d-4) * q n) ∧
    J m * q n ≤ J n * q m := by
  let q (k : ℕ) := coreQuota C d k N p x
  let J := juice C.path.levels
  change J m * q m ≤ J n * ((C.S.a m/C.S.a n)^(d-4) * q n) ∧ J m*q n ≤ J n*q m
  induction hm using Nat.decreasingInduction with
  | self => simp [(C.S.a_pos n).ne']
  | of_succ i hi ih =>
    obtain ⟨up,down⟩ := ih (hr.trans i.le_succ)
    let s := (C.path.levels.params (i+1)).columns
    let l : ℝ := (C.S.block i).val
    have hJ : 0 ≤ J i := zero_le_one.trans (juice_pos ..)
    have hs : 0 ≤ s := zero_le_one.trans (C.path.levels.params _).columns_ge
    have hl : 0 < l := by dsimp [l]; positivity
    have jj : J (i+1) = s*J i := juice_step ..
    have spacing : C.S.a i / C.S.a n = l*(C.S.a (i+1)/C.S.a n) := by
      rw [C.S.a_step i]
      field_simp [hl.ne', (C.S.a_pos n).ne']
      rfl
    have st := two_sided_core_step hG T.system.costs.cost T.system.costs.back
      (T.columns d N p ((hr.trans hi.le).trans hn) i hr (hi.trans_le hn))
      ((C.factory d N p).terminal.symm x)
    change q i ≤ s*(l^(d-4)*q (i+1)) ∧ q (i+1) ≤ s*q i at st
    constructor
    · calc
        J i*q i ≤ J i*(s*(l^(d-4)*q (i+1))) := mul_le_mul_of_nonneg_left st.1 hJ
        _ = l^(d-4)*(J (i+1)*q (i+1)) := by rw [jj]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left up (pow_pos hl _).le
        _ = _ := by rw [spacing,mul_pow]; ring
    · calc
        J i*q n = (J i/J (i+1))*(J (i+1)*q n) := by
          field_simp [(show 0 < J (i+1) from zero_lt_one.trans_le (juice_pos ..)).ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left down (div_nonneg hJ (zero_le_one.trans (juice_pos ..)))
        _ ≤ (J i/J (i+1))*(J n*(s*q i)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left st.2 (zero_le_one.trans (juice_pos ..)))
            (div_nonneg hJ (zero_le_one.trans (juice_pos ..)))
        _ = J n*q i := by
          rw [jj]
          field_simp [(show 0 < J i from zero_lt_one.trans_le (juice_pos ..)).ne',
            (show 0 < s from zero_lt_one.trans_le (C.path.levels.params _).columns_ge).ne']

end OctoberRecovery.Sharp

#print axioms OctoberRecovery.Sharp.two_sided_core_step
#print axioms OctoberRecovery.Sharp.core_prices_interval
