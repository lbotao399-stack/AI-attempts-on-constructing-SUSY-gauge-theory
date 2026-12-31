import ChargeLimit.FlatMixed

/-! Extrapolate the constant Ward value using the side term on
strictly positive times. The side term alone is evaluated at zero. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology ContDiff
namespace ChargeLimit.Flat
open VacuumSign
variable {K n m p : ℕ} {s t h R J C D L M ρ : ℝ}
variable {A B U : ℝ → ℝ → ℝ} {f g P : ℝ → ℝ}
variable {φ ψ χ ζ : Profile} {j g₄ G : Current}
variable {c d x y z : ℝ} {F : ℝ → ℝ → ℝ}

def SideBound (p : ℕ) (U : ℝ → ℝ → ℝ) : Prop :=
  ∃ D : ℝ, ∀ᶠ R in atTop, U R 0 = 0 ∧ ∀ h ∈ Ioc (0:ℝ) 1,
    |Δ (2*p+1) h (U R) 0| ≤ D*R^2*h^(2*p+1)

lemma diff_constant (n : ℕ) (h d t : ℝ) :
    Δ (n+1) h (fun _ => d) t = 0 := by
  induction n generalizing t with
  | zero => simp [diff_succ]
  | succ n ih => rw [diff_succ,ih,ih,sub_self]

lemma extrapolate_constant (hz : g 0 = 0) (hh : 0 < h)
    (he : |Δ (m+1) h g 0| ≤ L)
    (hb : ∀ t ∈ Icc h ((↑(m+1 : ℕ))*h), |d-g t| ≤ M) :
    |d| ≤ (2^(m+1)-1)*M + L := by
  have hx := predict_bound (n:=m+1) (f:=(fun _ => d)-g) hh.le hb
  rw [predict_sub,predict,predict,hz,diff_constant] at hx
  rw [abs_le] at hx he ⊢
  constructor <;> linarith only [hx.1,hx.2,he.1,he.2]

lemma side_scale (hs : 0 < s) (p : ℕ) (D : ℝ) :
    D*(s^p)^2*(s⁻¹)^(2*p+1) = D/s := by
  rw [inv_pow,pow_succ s (2*p),← pow_mul,Nat.mul_comm p 2]
  field_simp

theorem side_elimination (hp : 0 < p) (v : SideBound p U)
    (hm : ∀ᶠ s in atTop, ∀ t, s⁻¹ ≤ t → |d-U (s^p) t| ≤ M/s) : d = 0 := by
  obtain ⟨D,hD⟩ := v
  have hw := tendsto_pow_atTop (α:=ℝ) hp.ne'
  have hg : Tendsto (fun s : ℝ => ((2^(2*p+1)-1)*M+D)/s) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  apply abs_eq_zero.mp
  refine le_antisymm (ge_of_tendsto hg ?_) (abs_nonneg _)
  filter_upwards [eventually_ge_atTop (1:ℝ),hw.eventually hD,hm] with s hs hv hb
  have hs' := zero_lt_one.trans_le hs
  have he := hv.2 s⁻¹ ⟨inv_pos.mpr hs',inv_le_one_of_one_le₀ hs⟩
  rw [side_scale hs'] at he
  have hu := extrapolate_constant hv.1 (inv_pos.mpr hs') he
    (fun t ht => hb t ht.1)
  rwa [← mul_div_assoc,← add_div] at hu

end ChargeLimit.Flat
