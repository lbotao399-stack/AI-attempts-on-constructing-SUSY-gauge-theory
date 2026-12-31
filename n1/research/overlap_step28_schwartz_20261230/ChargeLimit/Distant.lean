import ChargeLimit.TwoLines
import ChargeLimit.Radii
import ChargeLimit.Total

/-! Locality on a distant strip. A bounded time translation enlarges
the support radius by at most one. -/
noncomputable section
open Paper Matrix
open scoped InnerProductSpace
namespace ChargeLimit.Physical

variable {T : QuantumTheory} {p : Bool} {a : Spatial} {r s : ℝ} {A : Op T}

lemma LocalAt.mono (h : LocalAt T a r p A) (hs : r ≤ s) : LocalAt T a s p A := by
  induction h with
  | one => exact .one
  | zero => exact .zero _
  | field l hf => exact .field l fun x hx => (hf _ hx).trans hs
  | smul z _ ih => exact .smul z ih
  | add _ _ ih ik => exact .add ih ik
  | mul _ _ ih ik => exact .mul ih ik

lemma LocalAt.adjoint (V : Kinematics T) (h : LocalAt T a r p A) :
    ∃ B, Adj A B := by
  induction h with
  | one => exact ⟨_,Adj.one _⟩
  | zero => exact ⟨_,Adj.zero _⟩
  | field l hf => exact ⟨_,field_adj V l _⟩
  | smul z _ ih =>
    obtain ⟨_,hB⟩ := ih
    exact ⟨_,hB.smul z⟩
  | add _ _ ih ik =>
    obtain ⟨_,hB⟩ := ih
    obtain ⟨_,hC⟩ := ik
    exact ⟨_,hB.add hC⟩
  | mul _ _ ih ik =>
    obtain ⟨_,hB⟩ := ih
    obtain ⟨_,hC⟩ := ik
    exact ⟨_,hB.mul hC⟩

theorem shift_field (V : Kinematics T) (x : X) (l : Paper.Field)
    (f : Test) (u : T.domain) :
    act V x 1 (T.field l f u) = T.field l (shiftBy x f) (act V x 1 u) := by
  apply Subtype.ext
  have he (y : X) : shiftBy x f (x + WithLp.toLp 2 (lorentz 1 *ᵥ y.ofLp)) = f y := by
    simp [lorentz_one]
  simpa only [act_val,covariance_one,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq,Finset.mem_univ,
    if_true] using V.covariant x 1 l f _ u (act V x 1 u) he rfl

lemma Within.strip {f : Test} (hf : Within 0 r f) (a : Spatial)
    {t : ℝ} (ht : |t| < 1) : Within a (r+1) (shiftBy (point a + atTime t) f) := by
  intro x hx
  have he : x - (point a + atTime t) ∈ tsupport f :=
    (continuous_id.sub (continuous_const (y:=point a + atTime t))).closure_preimage_subset
      (Function.support f) hx
  have ht' : ‖atTime t‖ ≤ 1 := by simpa [atTime,norm_smul,Real.norm_eq_abs] using ht.le
  have hh := hf _ he
  rw [point_zero,sub_zero,← sub_sub] at hh
  exact (sub_add_cancel (x-point a) (atTime t)) ▸
    ((norm_add_le (x-point a-atTime t) (atTime t)).trans (add_le_add hh ht'))

lemma shifted_word (V : Kinematics T) (w : Word) (hw : CompactWord w) :
    ∃ R : ℝ, ∀ (a : Spatial) (t : ℝ), |t| < 1 →
      ∃ B : Op T, LocalAt T a R (grade w) B ∧
        act V (point a + atTime t) 1 (vec V w) = B (vacuum V) := by
  induction w with
  | nil => exact ⟨0,fun _ _ _ => ⟨1,.one,fixed _ _ _⟩⟩
  | cons e w ih =>
    rcases e with ⟨l,f⟩
    obtain ⟨n,hn⟩ := supported.exists (compact_head hw)
    obtain ⟨r,hr⟩ := ih (compact_tail hw)
    refine ⟨max (n+1:ℝ) r,fun a t ht => ?_⟩
    obtain ⟨B,hB,h⟩ := hr a t ht
    have hf := (supported.within hn).strip a ht
    refine ⟨_,.mul ((LocalAt.field l hf).mono (le_max_left _ _)) (hB.mono (le_max_right _ _)),?_⟩
    change act V _ 1 (T.field l f (vec V w)) = _
    rw [shift_field,h]
    rfl

open ChargeLimit.Spectrum in
theorem LocalAt.strip_zero (V : Kinematics T) (h : LocalAt T 0 r p A)
    (hz : A (vacuum V) = 0) (w : Word) (hw : CompactWord w) :
    ∃ R : ℝ, ∀ s : ℝ, R < s → ∀ t : ℝ, |t| < 1 →
      A (act V (point (s • right) + atTime t) 1 (vec V w)) = 0 := by
  obtain ⟨b,hb⟩ := shifted_word V w hw
  let c := max 1 (max r b)
  have hc : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  refine ⟨6*c,fun s hs t ht => ?_⟩
  obtain ⟨B,hB,he⟩ := hb (s • right) t ht
  have hg : 6*c ≤ ‖(0:Spatial) - s • right‖ := by simpa using hs.le.trans (norm_right s)
  have ha : LocalAt T 0 c p A := h.mono ((le_max_left _ _).trans (le_max_right _ _))
  have hB' : LocalAt T (s • right) c (grade w) B :=
    hB.mono ((le_max_right _ _).trans (le_max_right _ _))
  have hm : A * B = _ := ha.swap V hc hg hB'
  rw [he,← Module.End.mul_apply,hm,LinearMap.smul_apply,Module.End.mul_apply,hz,map_zero,smul_zero]

end ChargeLimit.Physical
