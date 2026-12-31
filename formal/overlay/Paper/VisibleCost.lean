import Paper.Visible

/-! # The cost of constraining every root plaquette at fixed transports -/

namespace Paper.Readings
open Matrix MeasureTheory Filter
open scoped Matrix.Norms.L2Operator Topology ComplexOrder
attribute [local instance] YM.CF.opCStarAlgebra
noncomputable section
variable {N : ℕ+}

open Occupied
open YM.Lattice (Face Per)

/-- Each selected face has direction zero and contains the shifted
link corresponding to x. -/
def touches (x : Lattice N) (p : Face (Per (N*2))) : Prop :=
  p.2.val.1 = 0 ∧ (p.1 = unusedSite x ∨ p.1+unitStep p.2.val.2 = unusedSite x)

theorem touches_unique {x y : Lattice N} {p : Face (Per (N*2))}
    (a : touches x p) (b : touches y p) : x = y := by
  rcases a.2 with s|s <;> rcases b.2 with t|t
  · exact unused_injective (s.symm.trans t)
  · rw [s] at t
    exact absurd t (unused_step x y _)
  · rw [t] at s
    exact absurd s (unused_step y x _)
  exact unused_injective (s.symm.trans t)

theorem outside_patch {U : GaugeField (N*2)} (x : Lattice N) {d : ℝ}
    (h : U ∉ patch d x) :
    ∃ p : Face (Per (N*2)), touches x p ∧
      d < size (plaquette (shifted U) p.1 p.2.val.1 p.2.val.2) := by
  by_contra! b
  apply h
  change shifted U ∈ smallAt d x
  intro j h
  exact ⟨b (unusedSite x,⟨(0,j),h⟩) ⟨rfl,Or.inl rfl⟩,
    b (unusedSite x-unitStep j,⟨(0,j),h⟩) ⟨rfl,Or.inr (sub_add_cancel ..)⟩⟩

theorem patch_energy {U : GaugeField (N*2)} {d : ℝ} (z : 0 ≤ d)
    (S : Finset (Lattice N)) (h : ∀ x ∈ S, U ∉ patch d x) :
    (S.card:ℝ)*d^2 ≤ curvatureSum U := by
  classical
  have q := fun x hx => outside_patch x (h x hx)
  letI : Nonempty (Face (Per (N*2))) := ⟨(0,⟨(0,1),by decide⟩)⟩
  choose! p a b using q
  have f : Set.InjOn p (S : Set (Lattice N)) := by
    intro x hx y hy e
    exact touches_unique ((e : p x = p y) ▸ (a x hx) : touches x (p y)) (a y hy)
  let E := fun i : Face (Per (N*2)) => size (plaquette (shifted U) i.1 i.2.val.1 i.2.val.2)^2
  have y : ∑ _ ∈ S, d^2 ≤ ∑ i ∈ S.image p, E i := by
    rw [Finset.sum_image f]
    exact Finset.sum_le_sum (fun x hx => pow_le_pow_left₀ z (b x hx).le 2)
  rw [Finset.sum_const,nsmul_eq_mul] at y
  rw [← shifted_curvature]
  exact y.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    fun i _ _ => sq_nonneg _)

/-- Test the root face at every selected site. Only a site with
all six incident faces small receives the extra factor. -/
def faceFactor (d q : ℝ) (x : Lattice N) (U : GaugeField (N*2)) : ℝ :=
  (visible d x).indicator (fun _ => (1:ℝ)) U +
    q * (patch d x).indicator (fun _ => (1:ℝ)) U

theorem faceFactor_measurable (d q : ℝ) (x : Lattice N) : Measurable (faceFactor d q x) :=
  (measurable_const.indicator (visible_closed d x).measurableSet).add
    (measurable_const.mul (measurable_const.indicator (patch_closed d x).measurableSet))

theorem faceFactor_bound (d : ℝ) {q : ℝ} (p : 0 ≤ q) (x : Lattice N) (U : GaugeField (N*2)) :
    0 ≤ faceFactor d q x U ∧ faceFactor d q x U ≤ 1+q := by
  classical
  unfold faceFactor
  rw [Set.indicator_apply,Set.indicator_apply]
  split_ifs <;> constructor <;> linarith

theorem faceFactor_preserved {x y : Lattice N} (h : x ≠ y) (s d q : ℝ) (U : GaugeField (N*2)) :
    faceFactor d q y (rotate x s U) = faceFactor d q y U := by
  classical
  unfold faceFactor
  simp only [Set.indicator_apply,other_visible h,other_patch h]

theorem faceFactor_integrable {q : ℝ} (p : 0 ≤ q) (d : ℝ)
    (S : Finset (Lattice N)) (V : GaugeField N) {W : GaugeField (N*2) → ℝ}
    (b : Integrable W (gaugeMeasure (N*2))) :
    Integrable (fun U => (∏ y ∈ S, faceFactor d q y (Retained.insert V U)) * W U)
      (gaugeMeasure (N*2)) := by
  have m : Measurable (fun U => ∏ y ∈ S, faceFactor d q y (Retained.insert V U)) :=
    Finset.measurable_prod _ fun y _ => (faceFactor_measurable d q y).comp
      (Retained.insert_continuous.comp (continuous_const.prodMk continuous_id)).measurable
  refine b.bdd_mul m.aestronglyMeasurable (c:=(1+q)^S.card) (ae_of_all _ fun U => ?_)
  rw [Real.norm_of_nonneg (Finset.prod_nonneg (fun y _ => (faceFactor_bound d p y _).1))]
  refine (Finset.prod_le_prod (fun y _ => (faceFactor_bound d p y _).1)
    (fun y _ => (faceFactor_bound d p y _).2)).trans_eq ?_
  rw [Finset.prod_const]

theorem faceFactor_integral {d q s : ℝ} (u : 0 < d) (v : size (arc 0 s) = 3*d)
    (x : Lattice N) (V : GaugeField N) {W : GaugeField (N*2) → ℝ}
    (w : ∀ U, 0 ≤ W U) (b : Integrable W (gaugeMeasure (N*2)))
    (c : ∀ U, Retained.insert V U ∈ patch d x → q * W U ≤ W (rotate x s U)) :
    (∫ U, faceFactor d q x (Retained.insert V U) * W U ∂gaugeMeasure (N*2)) ≤
      ∫ U, W U ∂gaugeMeasure (N*2) := by
  let I := Retained.insert V
  let B := I ⁻¹' visible d x
  let A := I ⁻¹' patch d x
  have m : Measurable I :=
    (Retained.insert_continuous.comp (continuous_const.prodMk continuous_id)).measurable
  have mB : MeasurableSet B := m (visible_closed d x).measurableSet
  have mA : MeasurableSet A := m (patch_closed d x).measurableSet
  have e : A ⊆ rotate x s ⁻¹' Bᶜ := by
    intro U h
    change Retained.insert V (rotate x s U) ∉ visible d x
    rw [rotate_insert]
    exact leaves_visible u v x (patch_visible _ _ h)
  have k : Integrable (fun U => W (rotate x s U)) (gaugeMeasure (N*2)) := (rotate_preserves x s).integrable_comp_of_integrable b
  have f : (∫ U in A, q * W U ∂gaugeMeasure (N*2)) ≤
      ∫ U in Bᶜ, W U ∂gaugeMeasure (N*2) := by
    rw [← (rotate_preserves x s).setIntegral_preimage_emb (rotate_embedding x s) W Bᶜ]
    refine (setIntegral_mono_on (b.const_mul q).integrableOn k.integrableOn mA c).trans ?_
    refine setIntegral_mono_set k.integrableOn (ae_of_all _ fun U => w (rotate x s U)) ?_
    exact ae_of_all _ fun U => show U ∈ A → U ∈ rotate x s ⁻¹' Bᶜ from fun r => e r
  have r : (fun U => faceFactor d q x (I U) * W U) =
      fun U => B.indicator W U + A.indicator (fun Z => q * W Z) U := by
    classical
    funext U
    unfold faceFactor
    simp only [B,A,Set.indicator_apply,Set.mem_preimage]
    split_ifs <;> ring
  change (∫ U, faceFactor d q x (I U) * W U ∂gaugeMeasure (N*2)) ≤ _
  rw [r,integral_add (b.indicator mB) ((b.const_mul q).indicator mA),
    integral_indicator mB,integral_indicator mA]
  exact (add_le_add le_rfl f).trans_eq (integral_add_compl mB b)

/-- Insert one factor at a time. Each change of variables preserves
the factors attached to all the other sites. -/
theorem product_integral {q d s : ℝ} (p : 0 ≤ q) (u : 0 < d) (v : size (arc 0 s) = 3*d)
    (V : GaugeField N) {W : GaugeField (N*2) → ℝ}
    (w : ∀ U, 0 ≤ W U) (b : Integrable W (gaugeMeasure (N*2)))
    (c : ∀ x U, Retained.insert V U ∈ patch d x → q * W U ≤ W (rotate x s U))
    (S : Finset (Lattice N)) :
    (∫ U, (∏ y ∈ S, faceFactor d q y (Retained.insert V U)) * W U ∂gaugeMeasure (N*2)) ≤
      ∫ U, W U ∂gaugeMeasure (N*2) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    simp_rw [Finset.prod_insert hx,mul_assoc]
    refine le_trans (faceFactor_integral u v x V ?_ (faceFactor_integrable p d S V b) ?_) ih
    · intro U
      exact mul_nonneg (Finset.prod_nonneg (fun y _ => (faceFactor_bound d p y _).1)) (w U)
    intro U h
    have k : (∏ y ∈ S, faceFactor d q y (Retained.insert V (rotate x s U))) =
        ∏ y ∈ S, faceFactor d q y (Retained.insert V U) := by
      rw [rotate_insert]
      exact Finset.prod_congr rfl fun y hy => faceFactor_preserved
        (show x ≠ y by rintro rfl; exact hx hy) s d q _
    rw [k,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (c _ _ h)
      (Finset.prod_nonneg (fun y _ => (faceFactor_bound d p y _).1))

def visibleSet (N : ℕ+) (d : ℝ) : Set (GaugeField (N*2)) := ⋂ x : Lattice N, visible d x

theorem visibleSet_closed (N : ℕ+) (d : ℝ) : IsClosed (visibleSet N d) :=
  isClosed_iInter fun x => visible_closed d x

theorem visibleSet_mem {d : ℝ} {U : GaugeField (N*2)} :
    U ∈ visibleSet N d ↔ ∀ x : Lattice N, size (plaquette U (fineSite x) 0 1) ≤ d :=
  Set.mem_iInter

theorem half_patches {d : ℝ} (u : 0 < d) {U : GaugeField (N*2)}
    (b : curvatureSum U < (N.val:ℝ)^4*d^2/2) (S : Finset (Lattice N))
    (e : ∀ x, x ∈ S ↔ U ∈ patch d x) :
    N.val^4 ≤ S.card*2 := by
  classical
  have q := patch_energy u.le Sᶜ (U:=U) (fun x h => (mt (e x).mpr (Finset.mem_compl.mp h)))
  have z : (Sᶜ.card:ℝ)*2 < (N.val:ℝ)^4 :=
    (mul_lt_mul_iff_left₀ (pow_pos u 2)).mp (by linarith only [q,b])
  have k : Sᶜ.card*2 < N.val^4 := by exact_mod_cast z
  have j := Finset.card_compl_add_card S
  rw [show Fintype.card (Lattice N) = N.val^4 by
    unfold Lattice
    rw [Fintype.card_fun,ZMod.card,Fintype.card_fin]] at j
  omega

theorem faceFactor_square {q d : ℝ} (p : 0 ≤ q) (u : 0 < d)
    {U : GaugeField (N*2)} (a : U ∈ visibleSet N d)
    (b : curvatureSum U < (N.val:ℝ)^4*d^2/2) :
    (1+q)^(N.val^4) ≤ (∏ x : Lattice N, faceFactor d q x U)^2 := by
  classical
  let S := Finset.univ.filter fun x => U ∈ patch d x
  have k : (∏ x : Lattice N, faceFactor d q x U) = (1+q)^S.card := by
    rw [← Finset.prod_const]
    unfold S
    rw [Finset.prod_filter]
    refine Finset.prod_congr rfl fun x _ => ?_
    unfold faceFactor
    rw [Set.indicator_of_mem (Set.mem_iInter.mp a x),Set.indicator_apply]
    split <;> simp
  rw [k,← pow_mul]
  exact pow_le_pow_right₀ (by linarith) (half_patches u b S (by simp [S]))

theorem visible_cost {β d : ℝ} (u : 0 < d) {U : GaugeField (N*2)}
    (a : U ∈ visibleSet N d) (b : curvatureSum U < (N.val:ℝ)^4*d^2/2)
    (z : 24*β*d^2 ≤ Real.log (N.val:ℝ)) :
    1 ≤ Real.exp (-((N.val:ℝ)^2/130)) *
      ∏ x : Lattice N, faceFactor d (Real.exp (-(48*β*d^2))/64) x U := by
  let q := Real.exp (-(48*β*d^2))/64
  have p : 0 ≤ q := by unfold q; positivity
  have r := faceFactor_square p u a b
  have y := (inv_le_iff_one_le_mul₀ (by positivity)).mp (Occupied.separation_bound _ z)
  have k : 0 ≤ ∏ x : Lattice N, faceFactor d q x U :=
    Finset.prod_nonneg fun x _ => (faceFactor_bound d p x _).1
  refine (sq_le_sq₀ zero_le_one (mul_nonneg (Real.exp_pos _).le k)).mp ?_
  rw [one_pow,mul_pow,← Real.exp_nat_mul]
  rw [show ((2:ℕ):ℝ)*(-((N.val:ℝ)^2/130)) = -((N.val:ℝ)^2/65) by push_cast; ring]
  exact le_trans y (mul_le_mul_of_nonneg_left r (Real.exp_pos _).le)

/-- A two-part estimate for the event that the root face is small
at every matter site. The second term pays for the high-curvature part. -/
theorem visible_integral {β d s : ℝ} (u : 0 < d) (v : size (arc 0 s) = 3*d)
    (z : 24*β*d^2 ≤ Real.log (N.val:ℝ))
    (V : GaugeField N) {W : GaugeField (N*2) → ℝ}
    (w : ∀ U, 0 ≤ W U) (b : Integrable W (gaugeMeasure (N*2)))
    (c : ∀ x U, Retained.insert V U ∈ patch d x →
      Real.exp (-(48*β*d^2))/64 * W U ≤ W (rotate x s U))
    (r : ∀ U, (N.val:ℝ)^4*d^2/2 ≤ curvatureSum (Retained.insert V U) →
      W U ≤ (1/2:ℝ)^(N.val^4) * ∫ Y, W Y ∂gaugeMeasure (N*2)) :
    (∫ U, (visibleSet N d).indicator (fun _ => (1:ℝ)) (Retained.insert V U) * W U
        ∂gaugeMeasure (N*2)) ≤
      (Real.exp (-((N.val:ℝ)^2/130)) + (1/2:ℝ)^(N.val^4)) *
      ∫ Y, W Y ∂gaugeMeasure (N*2) := by
  let I := Retained.insert V
  let q := Real.exp (-(48*β*d^2))/64
  let A := Real.exp (-((N.val:ℝ)^2/130))
  let Z := ∫ Y, W Y ∂gaugeMeasure (N*2)
  let C := (1/2:ℝ)^(N.val^4) * Z
  let G := fun U => (∏ x : Lattice N, faceFactor d q x (I U)) * W U
  let S := I ⁻¹' visibleSet N d
  have p : 0 ≤ q := by unfold q; positivity
  have h : 0 ≤ A := (Real.exp_pos _).le
  have j : 0 ≤ Z := integral_nonneg w
  have k : 0 ≤ C := mul_nonneg (by positivity) j
  have n (U) : 0 ≤ G U :=
    mul_nonneg (Finset.prod_nonneg fun x _ => (faceFactor_bound d p x _).1) (w U)
  have m : MeasurableSet S := ((Retained.insert_continuous.comp
    (continuous_const.prodMk continuous_id)).measurable) (visibleSet_closed N d).measurableSet
  have g : Integrable G (gaugeMeasure (N*2)) := faceFactor_integrable p d _ V b
  have e : (fun U => (visibleSet N d).indicator (fun _ => (1:ℝ)) (I U) * W U) = S.indicator W := by
    funext U
    classical
    simp only [S,Set.indicator_apply,Set.mem_preimage]
    split <;> simp
  have t : ∀ U, S.indicator W U ≤ A * G U + C := by
    intro U
    by_cases a : U ∈ S
    · rw [Set.indicator_of_mem a]
      rcases le_or_gt ((N.val:ℝ)^4*d^2/2) (curvatureSum (I U)) with o|o
      · exact (r U o).trans (le_add_of_nonneg_left (mul_nonneg h (n _)))
      apply le_trans _ (le_add_of_nonneg_right k)
      unfold G
      rw [← mul_assoc]
      exact le_mul_of_one_le_left (w U) (visible_cost u a o z)
    rw [Set.indicator_of_notMem a]
    exact add_nonneg (mul_nonneg h (n _)) k
  have F := integral_mono (b.indicator m) ((g.const_mul A).add (integrable_const C)) t
  simp only [Pi.add_apply] at F
  rw [integral_add (g.const_mul A) (integrable_const C),integral_const_mul,
    integral_const,probReal_univ,one_smul] at F
  rw [e,add_mul]
  exact F.trans (add_le_add (mul_le_mul_of_nonneg_left
    (product_integral p u v V w b c Finset.univ) h) le_rfl)

/-- Uniform statement at fixed two-link transports. The small radius
d is fixed before beta, and t can shrink arbitrarily far below d. -/
theorem fibre_visible {c : SU2 → ℝ} (hc : IsCutoff c) :
    ∃ r : ℝ, 0 < r ∧ ∀ d : ℝ, 0 < d → d ≤ r →
    ∀ᶠ β : ℝ in atTop, ∀ N : ℕ+, 24*β*d^2 ≤ Real.log (N.val:ℝ) →
    ∀ t : ℝ, 0 < t → t ≤ d/256 →
    ∀ V ∈ fermionLinks '' Occupied.hardSet (N*2) t,
      let W := fun U => wilsonWeight β c (Retained.insert V U)
      let Z := ∫ U, W U ∂gaugeMeasure (N*2)
      0 < Z ∧
      (∫ U, (visibleSet N d).indicator (fun _ => (1:ℝ)) (Retained.insert V U) * W U
         ∂gaugeMeasure (N*2)) ≤
        (Real.exp (-((N.val:ℝ)^2/130)) + (1/2:ℝ)^(N.val^4)) * Z := by
  obtain ⟨r,u,q⟩ := Occupied.cutoff_ratio hc
  refine ⟨min (r/4) (2/3),by positivity,fun d v j => ?_⟩
  obtain ⟨s,e⟩ := Occupied.arc_choice v (by linarith only [(le_min_iff.mp j).2])
  have l : 4*d ≤ r := by linarith only [(le_min_iff.mp j).1]
  have y : ∀ g, size g ≤ d → c 1 / 2 ≤ c g :=
    fun g f => q 1 g (by simp [size,u.le]) (by linarith)
  filter_upwards [rough_weight hc v y,eventually_ge_atTop (0:ℝ)] with β h b N z t p k V a
  obtain ⟨X,w,rfl⟩ := a
  intro W Z
  have m : Continuous (wilsonWeight (N:=N*2) β c) := (wilsonFamily N β hc).continuous
  have o : Continuous W :=
    m.comp (Retained.insert_continuous.comp (continuous_const.prodMk continuous_id))
  have n := Wilson.nonnegative hc.nonneg (M:=N*2) β
  have f := fibre_lower (r:=d/256) X w _ m n
    (fun _ H => weight_lower hc b (by positivity) (by linarith) y H)
  have a := ball_positive (by positivity : 0 < d/256)
  have M := hc.one
  refine ⟨lt_of_lt_of_le (by positivity) f,visible_integral v e z _ (fun _ => n _)
    (o.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) ?_ ?_⟩
  · intro x U m
    unfold W
    rw [rotate_insert]
    exact rotate_weight hc b v (fun g h a b => q g h (a.trans l) (b.trans l)) e x m
  exact fun U m => h N t p k X w _ m

end
end Paper.Readings
