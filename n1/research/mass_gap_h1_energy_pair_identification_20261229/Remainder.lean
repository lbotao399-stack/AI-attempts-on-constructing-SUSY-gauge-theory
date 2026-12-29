import EnergyPair.Experiments
import XuGap.CutRemainder
import XuGap.HarmonicTest

/-!
# From ordered word estimates to the radial cutoff estimates

Damping orders, constants, time thresholds and exponents may differ
between the two orders and among the terms of the curl. A larger damping
order contracts the norm. The radial factor gains one decay power.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap.EnergyPair

set_option maxHeartbeats 700000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H}

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ]
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    (C : MultipletChart Z F)

variable {M N : ℝ → ℝ → H →L[ℂ] H} {K L : ℝ → V}
    {x : Spatial} {u v : V}

/-- The two coordinates of a ray operator are the cutoff and the signed
logarithmic radius, in that order. -/
def rayPair (C : MultipletChart Z F) (x : Spatial) (u v : V) (c t : ℝ) :=
  C.linePair physicalUnit x (-x) u v (Real.exp t) c

def raySource (C : MultipletChart Z F) (x : Spatial) (u v : V) (K : ℝ → V) : Prop :=
  ∃ (m : ℕ) (b δ : ℝ), 0 < δ ∧ ∀ᶠ t in atTop,
    fullData C x (-x) u v (Real.exp (-t)) (K t) m (b * Real.exp (-δ*t))

theorem estimate (h : raySource C x u v K) : CutRemainder C (rayPair C x u v) K := by
  obtain ⟨m,b,δ,hδ,h⟩ := h
  exact ⟨m,b,δ,hδ,h.mono fun _ ht => full_windows C ht⟩

theorem ray_iff (hx : x ≠ -x) :
    raySource C x u v K ↔ CutRemainder C (rayPair C x u v) K := by
  refine ⟨estimate C,?_⟩
  rintro ⟨m,b,δ,hδ,h⟩
  refine ⟨m,b,δ,hδ,?_⟩
  filter_upwards [h] with t ht
  have hne : Real.exp (-t) • x ≠ Real.exp (-t) • (-x) :=
    fun e => hx (smul_right_injective _ (Real.exp_ne_zero _) e)
  exact (windows_iff C hne _ _ _ _ _).mpr ht

theorem observed_ray {m : ℕ} {b δ : ℝ} (hx : x ≠ -x) (hd : 0 < δ)
    (h : ∀ᶠ t in atTop,
      observedData C x (-x) u v (Real.exp (-t)) (K t) m (b * Real.exp (-δ*t))) :
    raySource C x u v K := by
  refine ⟨m,b,δ,hd,?_⟩
  filter_upwards [h] with t ht
  have hne : Real.exp (-t) • x ≠ Real.exp (-t) • (-x) :=
    fun e => hx (smul_right_injective _ (Real.exp_ne_zero _) e)
  exact (full_iff C hne _ _ _ _ _).mpr (observed_identification C ht)

theorem scalar_ray {m : ℕ} {b δ : ℝ} (hd : 0 < δ)
    (h : ∀ᶠ t in atTop,
      scalarData C x (-x) u v (Real.exp (-t)) (K t) m (b * Real.exp (-δ*t))) :
    raySource C x u v K := by
  refine ⟨m,b,δ,hd,?_⟩
  filter_upwards [h] with t ht
  exact (full_iff C ht.2.1 _ _ _ _ _).mpr (scalar_identification C ht)

theorem physical_ray {m : ℕ} {b δ : ℝ} (hd : 0 < δ)
    (h : ∀ᶠ t in atTop, ∃ R : H →L[ℂ] H, ‖R‖ ≤ b * Real.exp (-δ*t) ∧
      spacelikeData C x (-x) u v (Real.exp (-t)) (K t) m R) : raySource C x u v K := by
  refine ⟨m,b,δ,hd,?_⟩
  filter_upwards [h] with t ht
  obtain ⟨R,hR,w⟩ := ht
  apply (full_iff C w.1 _ _ _ _ _).mpr
  have eq := fun {c : ℝ} (hc : 0 < c) => identify C (from_spacelike C w) hc
  refine ⟨R,⟨hR,fun c hc => eq hc⟩,?_⟩
  rintro Q ⟨_,t'⟩
  exact J.restore_ext m (fun c hc => (t' c hc).symm.trans (eq hc))

omit [CompleteSpace H] in
theorem lower_mono (J : JointSpectrum H) {m n : ℕ} (h : m ≤ n) (D : H →L[ℂ] H) :
    ‖J.lower n D‖ ≤ ‖J.lower m D‖ := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  have e : J.lower (m+k) D = J.lower k (J.lower m D) := by
    rw [J.lower_eq,J.lower_eq,J.lower_eq]
    calc
      _ = (J.damp k * J.damp m) * D * (J.damp m * J.damp k) := by
        rw [← J.damp_add,← J.damp_add,Nat.add_comm k m]
      _ = _ := by simp only [mul_assoc]
  rw [e]
  exact J.lower_cost _ _

omit [CompleteSpace H] in
theorem relax {m n : ℕ} {b δ γ t : ℝ} {D : H →L[ℂ] H}
    (h : ‖J.lower m D‖ ≤ b * Real.exp (-δ*t)) (hm : m ≤ n) (hd : γ ≤ δ) (ht : 0 ≤ t) :
    ‖J.lower n D‖ ≤ |b| * Real.exp (-γ*t) := by
  refine (lower_mono J hm D).trans (h.trans ?_)
  exact (mul_le_mul_of_nonneg_right (le_abs_self b) (Real.exp_pos _).le).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hd) ht)) (abs_nonneg _))

theorem plus (h : CutRemainder C M K) (g : CutRemainder C N L) :
    CutRemainder C (fun c t => M c t + N c t) (fun t => K t + L t) := by
  obtain ⟨m,b,δ,hδ,h⟩ := h
  obtain ⟨p,d,γ,hγ,g⟩ := g
  refine ⟨max m p,|b|+|d|,min δ γ,lt_min hδ hγ,?_⟩
  filter_upwards [h,g,eventually_ge_atTop 0] with t h₁ h₂ ht
  intro n
  have e : C.residual (fun c t => M c t + N c t) (fun t => K t + L t) t (1+n) =
      C.residual M K t (1+n) + C.residual N L t (1+n) := by
    simp only [MultipletChart.residual,Pi.sub_apply,map_add,Pi.add_apply]
    abel
  rw [JointSpectrum.dampedCut,e,map_add,add_mul]
  exact (norm_add_le _ _).trans (add_le_add
    (relax (h₁ n) (le_max_left _ p) (min_le_left _ γ) ht)
    (relax (h₂ n) (le_max_right m _) (min_le_right δ _) ht))

theorem neg (g : CutRemainder C N L) :
    CutRemainder C (fun c t => -N c t) (fun t => -L t) := by
  obtain ⟨m,b,δ,hδ,h⟩ := g
  refine ⟨m,b,δ,hδ,?_⟩
  filter_upwards [h] with t ht
  intro n
  have e : C.residual (fun c t => -N c t) (fun t => -L t) t (1+n) =
      - C.residual N L t (1+n) := by
    simp only [MultipletChart.residual,Pi.sub_apply,map_neg,Pi.neg_apply]
    abel
  rw [JointSpectrum.dampedCut,e,map_neg,norm_neg]
  exact ht n

theorem minus (h : CutRemainder C M K) (g : CutRemainder C N L) :
    CutRemainder C (fun c t => M c t - N c t) (fun t => K t - L t) := by
  simpa only [sub_eq_add_neg] using plus C h (neg C g)

theorem radius (h : CutRemainder C M K) :
    CutRemainder C (fun c t => (Real.exp t : ℂ) • M c t) (fun t => radiusC t • K t) := by
  obtain ⟨m,b,δ,hδ,h⟩ := h
  refine ⟨m,b,δ+1,by positivity,?_⟩
  filter_upwards [h] with t ht
  intro n
  have e : C.residual (fun c t => (Real.exp t : ℂ) • M c t) (fun t => radiusC t • K t)
      t (1+n) = (Real.exp (-t) : ℂ) • C.residual M K t (1+n) := by
    simp only [MultipletChart.residual,Pi.sub_apply,radiusC,map_smul,Pi.smul_apply,smul_sub]
  rw [JointSpectrum.dampedCut,e,map_smul]
  refine (norm_smul_le (Real.exp (-t) : ℂ) (J.lower m (C.residual M K t (1+n)))).trans ?_
  rw [Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  refine (mul_le_mul_of_nonneg_left (ht n) (Real.exp_pos _).le).trans_eq ?_
  rw [mul_left_comm,← Real.exp_add,show -t + -δ*t = -(δ+1)*t by ring]

#print axioms XuGap.EnergyPair.rayPair
#print axioms XuGap.EnergyPair.raySource
#print axioms XuGap.EnergyPair.estimate
#print axioms XuGap.EnergyPair.ray_iff
#print axioms XuGap.EnergyPair.observed_ray
#print axioms XuGap.EnergyPair.scalar_ray
#print axioms XuGap.EnergyPair.physical_ray
#print axioms XuGap.EnergyPair.lower_mono
#print axioms XuGap.EnergyPair.relax
#print axioms XuGap.EnergyPair.plus
#print axioms XuGap.EnergyPair.neg
#print axioms XuGap.EnergyPair.minus
#print axioms XuGap.EnergyPair.radius

end XuGap.EnergyPair
