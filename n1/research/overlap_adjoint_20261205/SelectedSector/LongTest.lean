import SelectedSector.FiniteMatch
import SelectedSector.Projection

/-! One-sided comparison of the real reflected four-point value
with the squared modulus of the normalized two-point reading.
Both are evaluated at the same cutoff. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

variable {D K : Type*} {p : Filter D} {c : D → Filter K}
    {f g : D → K → ℂ} {z w : ℂ}

def LongTest (p : Filter D) (c : D → Filter K) (u : ℕ → D → K → ℂ) (v : D → K → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop, ∃ᶠ d in p, ∃ᶠ t in c d, (u n d t).re - ‖v d t‖^2 < ε

theorem long_iff [p.NeBot] [∀ d, (c d).NeBot] {u : ℕ → D → K → ℂ} {v : D → K → ℂ}
    {x : ℕ → ℂ} (h : ∀ n, OrderedLimit p c (u n) (x n)) (hx : Tendsto x atTop (𝓝 z))
    (e : OrderedLimit p c v w) :
    LongTest p c u v ↔ z.re ≤ ‖w‖^2 := by
  have hb (n) := (h n).binary e (fun a b => a - (‖b‖^2 : ℝ)) (by fun_prop)
  have ht := (Complex.continuous_re.tendsto _).comp (hx.sub_const ((‖w‖^2 : ℝ):ℂ))
  simp only [Function.comp_def,Complex.sub_re,Complex.ofReal_re] at ht
  constructor
  · intro q
    by_contra! hq
    have hp := sub_pos.mpr hq
    obtain ⟨n,hn,ha⟩ := ((q _ (half_pos hp)).and_eventually
      (ht.eventually (lt_mem_nhds (half_lt_self hp)))).exists
    have eq := (hb n).test (u:=fun y => (z.re - ‖w‖^2) / 2 < y.re)
      (Complex.continuous_re.continuousAt.eventually
        (lt_mem_nhds (by simpa only [Complex.sub_re,Complex.ofReal_re] using ha)))
    obtain ⟨d,hd,h₀⟩ := (hn.and_eventually eq).exists
    obtain ⟨t,ha',hb'⟩ := (hd.and_eventually h₀).exists
    simp only [Complex.sub_re,Complex.ofReal_re] at hb'
    exact (not_lt_of_ge hb'.le) ha'
  intro q ε hε
  apply (ht.eventually (gt_mem_nhds ((sub_nonpos.mpr q).trans_lt hε))).frequently.mono
  intro n hn
  have eq := (hb n).test (u:=fun y => y.re < ε)
    (Complex.continuous_re.continuousAt.eventually
      (gt_mem_nhds (by simpa only [Complex.sub_re,Complex.ofReal_re] using hn)))
  simp only [Complex.sub_re,Complex.ofReal_re] at eq
  exact eq.frequently.mono fun _ hd => hd.frequently

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {S : JointSpectrum H}

theorem ground_variance {Ω v : H} (hn : ‖Ω‖ = 1) (hΩ : S.cut 0 Ω = Ω) :
    ‖S.cut 0 v‖^2 ≤ ‖⟪Ω,v⟫_ℂ‖^2 ↔ S.cut 0 v = ⟪Ω,v⟫_ℂ • Ω := by
  constructor
  · intro h
    have e := orthogonal_defect S Ω v (S.cut 0 v) hn hΩ ((S.cut_band 0).idem _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (e.trans (sub_nonpos.mpr h)) (sq_nonneg _))))
  · intro h
    rw [h,norm_smul,hn,mul_one]

#print axioms XuGap.SelectedSector.LongTest
#print axioms XuGap.SelectedSector.long_iff
#print axioms XuGap.SelectedSector.ground_variance
end XuGap.SelectedSector
