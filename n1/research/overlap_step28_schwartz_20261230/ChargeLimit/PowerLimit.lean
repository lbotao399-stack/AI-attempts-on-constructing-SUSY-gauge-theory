import ChargeLimit.BilinearVector
import ChargeLimit.ScaleDensity
import ChargeLimit.ScalarForms

/-! A putative nonzero power limit is a translation invariant positive
two-point form. Its continuity in the right slot is a conclusion of
uniform boundedness. -/
noncomputable section
open Paper Filter
open scoped InnerProductSpace Topology
namespace ChargeLimit.Ordered
open Physical

def magnify (m : Word → ℂ) (d s : ℝ) (f g : Test) : ℂ :=
  ↑(s ^ (-d)) * connected m (dilate s f) (dilate s g)

def PowerLimit (m : Word → ℂ) (d : ℝ) (L : Test → Test → ℂ) : Prop :=
  ∀ f g, Tendsto (fun s => magnify m d s f g) (𝓝[>] 0) (𝓝 (L f g))

lemma running_iff (m : Word → ℂ) :
    RunningTwoPoint m ↔ (∃ f g, connected m f g ≠ 0) ∧
      ¬∃ (d : ℝ) (L : Test → Test → ℂ), (∃ f g, L f g ≠ 0) ∧ PowerLimit m d L := by
  apply and_congr_right
  intro _
  refine not_congr (exists_congr fun d => exists_congr fun L => and_congr_right fun _ => ?_)
  constructor
  · intro h f g
    exact h f g (fun s => dilate s f) (fun s => dilate s g)
      (fun _ hs => dilate_at hs f) (fun _ hs => dilate_at hs g)
  · intro h f g u v hu hv
    refine (h f g).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [dilate_unique hs (hu s hs),dilate_unique hs (hv s hs)]
    rfl

variable {T : QuantumTheory} (W : IsWightman T) {d : ℝ} {L : Test → Test → ℂ}

lemma magnify_form (d s : ℝ) (f : Test) :
    IsForm (fun g => magnify (vacuumNumber (kin W)) d s f g) := by
  refine ⟨(↑(s^(-d)) : ℂ) • ((innerSL ℂ (fluctuation W (mirror (dilate s f)))).comp
    ((fluctuation W).comp (dilate s))),?_⟩
  funext g
  rw [magnify,connected_inner W]
  rfl

lemma diagonal_eq (d : ℝ) {s : ℝ} (hs : 0 < s) (g : Test) :
    magnify (vacuumNumber (kin W)) d s (mirror g) g =
      ↑(s^(-d)) * (‖fluctuation W (dilate s g)‖^2:ℂ) := by
  rw [magnify,dilate_mirror hs,connected_norm W]

lemma magnify_schwarz (d : ℝ) {s : ℝ} (hs : 0 < s) (f g : Test) :
    ‖magnify (vacuumNumber (kin W)) d s f g‖ ^ 2 ≤
      ‖magnify (vacuumNumber (kin W)) d s f (mirror f)‖ *
        ‖magnify (vacuumNumber (kin W)) d s (mirror g) g‖ := by
  rw [show magnify (vacuumNumber (kin W)) d s f (mirror f) =
      ↑(s^(-d)) * (‖fluctuation W (dilate s (mirror f))‖^2:ℂ) from
        by simpa only [mirror_twice] using diagonal_eq W d hs (mirror f),
    diagonal_eq W d hs,magnify,connected_inner W,dilate_mirror hs]
  simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_norm,mul_pow]
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜:=ℂ) _ _) 2) (sq_nonneg _)).trans_eq ?_
  ring

variable (p : PowerLimit (vacuumNumber (kin W)) d L)
include p

lemma PowerLimit.form (f : Test) : IsForm (L f) :=
  IsForm.limit (magnify_form W d · f) (p f)

lemma PowerLimit.null {g : Test} (h : L (mirror g) g = 0) (f : Test) : L f g = 0 := by
  have he := le_of_tendsto_of_tendsto ((p f g).norm.pow 2)
    ((p f (mirror f)).norm.mul (p (mirror g) g).norm)
    (eventually_mem_nhdsWithin.mono fun _ hs => magnify_schwarz W d hs f g)
  rw [h,norm_zero,mul_zero] at he
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm he (sq_nonneg _)))

end ChargeLimit.Ordered
