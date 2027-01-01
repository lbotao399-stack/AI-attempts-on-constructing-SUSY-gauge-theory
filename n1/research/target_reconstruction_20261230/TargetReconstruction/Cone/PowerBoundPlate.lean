import TargetReconstruction.Cone.Power
import TargetReconstruction.Cone.Steps
import TargetReconstruction.Cone.Heat

namespace TargetReconstruction.Cone.Power
open Complex MeasureTheory Filter Paper Heat
open scoped Topology ContDiff SchwartzMap
noncomputable section

/-- A power bound on the unit interval, with a nonnegative coefficient. -/
def Growth (f : ℝ → ℝ) : Prop := ∃ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → f t ≤ C / t^n

variable {f g : ℝ → ℝ}

lemma Growth.mono (hg : Growth g) (h : ∀ t, 0 < t → t ≤ 1 → f t ≤ g t) : Growth f := by
  obtain ⟨n,C,hC,b⟩ := hg
  exact ⟨n,C,hC,fun t ht h1 => (h t ht h1).trans (b t ht h1)⟩

lemma Growth.add (hf : Growth f) (hg : Growth g) : Growth fun t => f t + g t := by
  obtain ⟨m,A,hA,a⟩ := hf
  obtain ⟨n,B,hB,b⟩ := hg
  refine ⟨m+n,A+B,add_nonneg hA hB,fun t ht h1 => ?_⟩
  rw [add_div]
  exact add_le_add ((a t ht h1).trans (div_le_div_of_nonneg_left hA (by positivity)
    (pow_le_pow_of_le_one ht.le h1 (by omega)))) ((b t ht h1).trans
    (div_le_div_of_nonneg_left hB (by positivity) (pow_le_pow_of_le_one ht.le h1 (by omega))))

lemma Growth.mul (hf : Growth f) (hg : Growth g) (hf' : ∀ t, 0 ≤ f t) (hg' : ∀ t, 0 ≤ g t) :
    Growth fun t => f t * g t := by
  obtain ⟨m,A,hA,a⟩ := hf
  obtain ⟨n,B,hB,b⟩ := hg
  refine ⟨m+n,A*B,mul_nonneg hA hB,fun t ht h1 => ?_⟩
  rw [pow_add,← div_mul_div_comm]
  exact mul_le_mul (a t ht h1) (b t ht h1) (hg' t) ((hf' t).trans (a t ht h1))

def dilate (t : ℝ) : Space →L[ℝ] Space where
  toFun x := WithLp.toLp 2 fun i => if i = 3 then x i / t else x i
  map_add' x y := by ext i; by_cases h : i = 3 <;> simp [h,add_div]
  map_smul' c x := by ext i; by_cases h : i = 3 <;> simp [h,mul_div_assoc]
  cont := by
    apply PiLp.continuous_toLp 2 _ |>.comp
    refine continuous_pi fun i => ?_
    by_cases h : i = 3 <;> simp only [h,if_true,if_false] <;> fun_prop

lemma dilate_bounds {t : ℝ} (ht : 0 < t) (h1 : t ≤ 1) :
    (∀ x, ‖x‖ ≤ ‖dilate t x‖) ∧ ‖dilate t‖ ≤ t⁻¹ := by
  have coord (x : Space) (i : Fin 4) :
      ‖x i‖ ≤ ‖dilate t x i‖ ∧ ‖dilate t x i‖ ≤ ‖t⁻¹ • x i‖ := by
    have le : ‖x i‖ ≤ ‖x i‖ / t := le_div_iff₀ ht |>.mpr (mul_le_of_le_one_right (norm_nonneg _) h1)
    by_cases e : i = 3 <;> simpa [dilate,e,norm_div,Real.norm_of_nonneg ht.le,← div_eq_inv_mul] using le
  constructor
  · intro x
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (coord x i).1 _
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    rw [← Real.norm_of_nonneg (inv_nonneg.mpr ht.le),← norm_smul]
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (coord x i).2 _

def centered (η : ℝ → ℝ) (g : (Fin 3 → ℝ) → ℝ) (z t : ℝ) (x : Space) :=
  plate η t g (x - back (z*t))

variable {η : ℝ → ℝ} {b : (Fin 3 → ℝ) → ℝ}

lemma centered_bump (hη : TimeBump η) (hb : Bump b) (z : ℝ) {t : ℝ} (ht : 0 < t) :
    TestBump (centered η b z t) :=
  move_bump ⟨(plate_smooth hη hb ht).1,(plate_smooth hη hb ht).2.1⟩ _

lemma rescale (η : ℝ → ℝ) (b : (Fin 3 → ℝ) → ℝ) (z : ℝ) {t : ℝ} (ht : 0 < t) :
    centered η b z t = fun x => t⁻¹ • ((centered η b z 1) ∘ dilate t) x := by
  funext x
  have e (i : Fin 3) : i.castSucc ≠ (3 : Fin 4) := by fin_cases i <;> decide
  simp [centered,plate,back,axis,dilate,e,add_div,
    mul_div_cancel_right₀ _ ht.ne',real_smul,mul_assoc]

lemma one_seminorm (hη : TimeBump η) (hb : Bump b) (z : ℝ) (k n : ℕ) :
    Growth fun t => SchwartzMap.seminorm ℂ k n (test (centered η b z t)) := by
  let F := test (centered η b z 1)
  let C := SchwartzMap.seminorm ℂ k n F
  have hC : 0 ≤ C := apply_nonneg _ _
  refine ⟨n+1,C,hC,fun t ht h1 => ?_⟩
  apply SchwartzMap.seminorm_le_bound _ _ _ _ (by positivity)
  intro x
  have e : ⇑(test (centered η b z t)) = t⁻¹ • (F ∘ dilate t) := by
    rw [test_eq (centered_bump hη hb z ht),rescale _ _ _ ht,Pi.smul_def]
    unfold F
    rw [test_eq (centered_bump hη hb z one_pos)]
  have hf := (F.smooth n).comp (dilate t).contDiff
  rw [e,iteratedFDeriv_const_smul_apply hf.contDiffAt, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr ht.le),
    (dilate t).iteratedFDeriv_comp_right (F.smooth n) _ le_rfl]
  obtain ⟨h,h'⟩ := dilate_bounds ht h1
  have aux := (iteratedFDeriv ℝ n F (dilate t x)).norm_compContinuousLinearMap_le (fun _ => dilate t)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at aux
  calc
    _ ≤ ‖dilate t x‖ ^ k * (t⁻¹ * (‖iteratedFDeriv ℝ n F (dilate t x)‖ * (t⁻¹)^n)) := by
      gcongr
      · exact h _
      · exact aux.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h' _) (norm_nonneg _))
    _ = ‖dilate t x‖ ^ k * ‖iteratedFDeriv ℝ n F (dilate t x)‖ / t^(n+1) := by rw [pow_succ, inv_pow]; field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (SchwartzMap.le_seminorm ℂ k n F _) (by positivity)

lemma seminorms (hη : TimeBump η) (hb : Bump b) (z : ℝ) (s : Finset (ℕ × ℕ)) :
    Growth fun t => s.sup (schwartzSeminormFamily ℂ Space ℂ) (test (centered η b z t)) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,0,le_rfl,by simp⟩
  | @insert p s hp ih =>
    refine ((one_seminorm hη hb z p.1 p.2).add ih).mono fun t ht h1 => ?_
    rw [Finset.sup_insert,Seminorm.sup_apply]
    exact max_le (le_add_of_nonneg_right (apply_nonneg _ _)) (le_add_of_nonneg_left (apply_nonneg _ _))

/-- Localize a time profile by peeling off a bump from each member of a finite cover. -/
lemma localize (hη : TimeBump η) (P : (ℝ → ℝ) → Prop) (h0 : P 0)
    (add : ∀ f g, TimeBump f → TimeBump g → tsupport f ⊆ tsupport η → tsupport g ⊆ tsupport η →
      P f → P g → P (f + g))
    (loc : ∀ z ∈ tsupport η, ∃ r : ℝ, 0 < r ∧ ∀ f, TimeBump f → tsupport f ⊆ tsupport η →
      tsupport f ⊆ Metric.closedBall z r → P f) : P η := by
  classical
  let Z := ↥(tsupport η)
  choose r hr H using fun z : Z => loc z z.property
  obtain ⟨s,hs⟩ := hη.1.2.isCompact.elim_finite_subcover
    (fun z : Z => Metric.ball (z : ℝ) (r z / 2)) (fun _ => Metric.isOpen_ball)
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x,hx⟩,Metric.mem_ball_self (half_pos (hr _))⟩)
  suffices ∀ f, TimeBump f → tsupport f ⊆ tsupport η →
      tsupport f ⊆ ⋃ z ∈ s, Metric.ball (z : ℝ) (r z / 2) → P f from this η hη (fun _ e => e) hs
  clear hs
  induction s using Finset.induction_on with
  | empty =>
    intro f _ _ hf
    simp only [Finset.notMem_empty,Set.iUnion_of_empty,Set.iUnion_empty,Set.subset_empty_iff] at hf
    have e : f = 0 := by
      funext x
      by_contra h
      have : x ∈ tsupport f := subset_tsupport f h
      rw [hf] at this
      exact this
    rwa [e]
  | @insert z s hz ih =>
    intro f hf he hc
    let u : ContDiffBump (z : ℝ) := ⟨r z/2,r z,half_pos (hr z),half_lt_self (hr z)⟩
    let g := fun x => f x * u x
    let v := fun x => f x * (1 - u x)
    have hg : tsupport g ⊆ tsupport f := tsupport_mul_subset_left
    have hv : tsupport v ⊆ tsupport f := tsupport_mul_subset_left
    have bg : TimeBump g := ⟨⟨hf.1.1.mul u.contDiff,hf.1.2.mul_right⟩,fun x hx => hf.2 _ (hg hx)⟩
    have bv : TimeBump v := ⟨⟨hf.1.1.mul (contDiff_const.sub u.contDiff),hf.1.2.mul_right⟩,
      fun x hx => hf.2 _ (hv hx)⟩
    rw [show f = g + v by funext x; simp [g,v]; ring]
    refine add g v bg bv (hg.trans he) (hv.trans he)
      (H z g bg (hg.trans he) (tsupport_mul_subset_right.trans u.tsupport_eq.subset))
      (ih v bv (hv.trans he) ?_)
    intro x hx
    obtain ⟨w,hw,hw'⟩ := Set.mem_iUnion₂.mp (hc (hv hx))
    rcases Finset.mem_insert.mp hw with rfl|hs
    · exfalso
      have h : tsupport v ⊆ (Metric.ball (w : ℝ) (r w/2))ᶜ := by
        refine closure_minimal (fun y hy hy' => hy ?_) Metric.isOpen_ball.isClosed_compl
        simp [v,u.one_of_mem_closedBall (Metric.ball_subset_closedBall hy')]
      exact h hx hw'
    · exact Set.mem_iUnion₂.mpr ⟨w,hs,hw'⟩

end
end TargetReconstruction.Cone.Power
