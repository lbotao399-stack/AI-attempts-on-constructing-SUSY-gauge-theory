import ChargeLimit.FlatRemainder

/-! Vanishing of the scalar Ward reading of a thin word. The
mixed term is controlled at small positive dates by two scalar
polarizations. The side term is removed by its own stencil. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology ContDiff
namespace ChargeLimit.Flat
open VacuumSign
variable {K n m p : ℕ} {s t h R J C D L M ρ : ℝ}
variable {A B U : ℝ → ℝ → ℝ} {f g P : ℝ → ℝ}
variable {φ ψ χ ζ : Profile} {j g₄ G : Current}
variable {c d x y z : ℝ} {F : ℝ → ℝ → ℝ}

def Polarized (c d : ℝ) (A B F U : ℝ → ℝ → ℝ) : Prop :=
  ∀ᶠ R in atTop, MatrixTest c (A R) (B R) (F R) ∧
    ∀ t, 0 < t → d = F R t + U R t

theorem mixed_ward (hp : 0 < p) (hc : 0 ≤ c) (hw : CurrentBound p K A)
    (hb : WordBound p K B) (hv : SideBound p U) (q : Polarized c d A B F U) :
    d = 0 := by
  obtain ⟨M,_,hm⟩ := mixed_bound hw hb hc
  apply side_elimination (M:=M) hp hv
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_pow_atTop (α:=ℝ) hp.ne').eventually q] with s hs hq
  intro t ht
  have he := hq.2 t ((inv_pos.mpr (zero_lt_one.trans_le hs)).trans_le ht)
  rw [he,add_sub_cancel_right]
  exact hm s hs _ hq.1 t ht

theorem ward (h₀ : Separated n ζ g₄ P 0 C D) (q : Reflection φ g₄)
    (v : Shape φ) (hj : Jet (n-1) P (Icc 0 n) J)
    (hG : WordKernel G K (3*radiusPower K n) ρ L M)
    (hχ : Continuous χ) (hk : HasCompactSupport χ)
    (hc : 0 ≤ c) (hu : SideBound (radiusPower K n) U)
    (hr : Polarized c d (panel (corr φ) g₄) (panel χ G) F U) :
    d = 0 :=
  mixed_ward (power_pos K n) hc (current_bound h₀ q v hj K)
    (hG.bound (power_pos K n) hχ hk) hu hr

end ChargeLimit.Flat
