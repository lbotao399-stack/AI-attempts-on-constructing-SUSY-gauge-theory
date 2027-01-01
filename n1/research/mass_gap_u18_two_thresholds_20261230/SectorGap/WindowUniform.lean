import SectorGap.WindowDiagonal

/-!
# Recovering uniform finite tests from the limiting sign

On any fixed compact interval away from zero, failure at moving
nodes has a subsequence with both limiting partition readings
strictly positive. The heights need no upper bound at finite cutoff.
-/

noncomputable section
open Set Filter Topology LatticeGap LatticeDag.Energy
namespace SectorGap.RatioTest
open ZeroGrid FromMoments BareRunning BareRunning.Schedule EnergyGrid

variable {s : Schedule} {L : Listing s.drive} {i : ℕ} {a b K γ ε : ℝ}

theorem uniform (rel : L.Relative) (he : 0 < ε) (hg : 0 < γ)
    (ha : 0 < a) (hb : b ≤ s.cost)
    (q : ∀ x H e, Reached L i x H e → x ≤ s.cost → H ≤ K → -e ≤ ε/2) :
    ∀ᶠ N in atTop, ∀ y ∈ Icc a b, Station L i N K γ ε y := by
  by_contra bad
  obtain ⟨c,hc,no⟩ := extraction_of_frequently_atTop (not_eventually.mp bad)
  have fail (j : ℕ) : ∃ y ∈ Icc a b,
      Real.exp (-(vol s.family i*K)) ≤ L.sizeA i (c j) y ∧
      γ ≤ Listing.rawRatio s.family i (c j) y ∧ ε < -energy (s.family.tr y) i (c j) := by
    have h := no j
    unfold Station at h
    push_neg at h
    exact h
  choose y hy vac rat en using fail
  obtain ⟨x,hx,k,hk,tx⟩ := isCompact_Icc.tendsto_subseq hy
  have inside' {u : ℝ} (hu : u ∈ Icc a b) : u ∈ Ioo s.family.lo s.family.hi :=
    FiniteCell.interior ⟨ha.trans_le hu.1,hu.2.trans hb⟩
  have mx := Ioo_subset_Icc_self (inside' hx)
  have S := cap L rel
  have R := L.rate_iff.mp s.rate
  obtain ⟨d,hd,D,P,m,u⟩ := extract S R i (c ∘ k)
  let j := k ∘ d
  have g := tx.comp hd.tendsto_atTop
  have da : Tendsto (fun l => L.sizeA i (c (j l)) (y (j l))) atTop (𝓝 (D x).re) :=
    (moving u.ta u.da (inside L.scalar.disk mx) g).congr
      fun l => L.ordinary_real (Ioo_subset_Icc_self (inside' (hy (j l)))) i _
  have dp : Tendsto (fun l => L.sizeP i (c (j l)) (y (j l))) atTop (𝓝 (P x).re) :=
    (moving u.tp u.dp (inside L.scalar.disk mx) g).congr
      fun l => L.magnetic_real (Ioo_subset_Icc_self (inside' (hy (j l)))) i _
  have low := ge_of_tendsto' da (fun l => vac (j l))
  have pos := (Real.exp_pos _).trans_le low
  have hp : 0 < (P x).re :=
    (mul_pos pos hg).trans_le (le_of_tendsto_of_tendsto' (da.mul_const γ) dp (fun l =>
      mul_le_mul_of_nonneg_left (rat (j l)) ((Real.exp_pos _).le.trans (vac (j l)))))
  have f := u.fixed S R mx
    (show 0 < (m x).re by rw [u.bare_one (unit_rate L i) mx]; exact one_pos)
  obtain ⟨H,hD,z⟩ := f.limits (inside' hx) pos hp
  have height : H ≤ K := by
    change (D x).re = Real.exp (-(vol s.family i * H)) at hD
    rw [hD,Real.exp_le_exp,neg_le_neg_iff] at low
    exact (mul_le_mul_iff_of_pos_left (vol_pos s.family i)).mp low
  have sgn := q x H _ ⟨inside' hx,_,(hc.comp hk).comp hd,_,z⟩ (hx.2.trans hb) height
  have e := u.moving_energy S R (unit_rate L i) mx g
    (fun l => inside' (hy (j l))) pos hp
  exact (not_le_of_gt (half_lt_self he))
    ((ge_of_tendsto' e.neg (fun l => (en (j l)).le)).trans sgn)

end SectorGap.RatioTest

#print axioms SectorGap.RatioTest.uniform
