import SectorGap.Plateau
import SectorGap.Radii

/-!
# The translation generator cannot have an isolated transfer at zero

Both radii give the same charge action in the limit. A translation-
invariant reading would scale by eight. Hence the action vanishes.
-/

noncomputable section

open scoped Topology InnerProductSpace
open GoT GoT.Band GoT.TransferSupport MeasureTheory Filter
open SectorGap.Local SectorGap.Frequency

namespace SectorGap.Windows

variable {T : Theory} {m : ℝ} {V : T.L} {A B : Module.End ℂ T.U.smooth}

theorem int_elt (h : SYM T) (w v : T.U.smooth) (V : T.L) (f g : Test) :
    Integrable (fun x => f x * elt V w v (tr x g)) := by
  obtain ⟨C,S,b⟩ := vec_bound h V v
  refine int_tr (elt V w v) S (‖(w : T.H)‖ * C) (fun u => ?_) f g
  rw [mul_assoc]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (b u) (norm_nonneg _))

theorem average (h : SYM T) (adj : IsAdj A B) (V : T.L) (w v : T.U.smooth) (f g : Test) :
    Integrable (fun x => f x * weak V A w v (tr x g)) ∧
      ∫ x, f x * weak V A w v (tr x g) = weak V A w v (conv f g) := by
  have e (k : Test) : weak V A w v k = elt V w (A v) k - elt V (B w) v k := by
    rw [weak,LinearMap.sub_apply,Submodule.coe_sub,inner_sub_right,Module.End.mul_apply,
      Module.End.mul_apply,adj]
    rfl
  simp only [e,mul_sub]
  have a := int_elt h w (A v) V f g
  have b := int_elt h (B w) v V f g
  exact ⟨a.sub b,by rw [integral_sub a b,elt_conv h,elt_conv h]⟩

def action (A : Module.End ℂ T.U.smooth) (w v : T.U.smooth) : ℂ :=
  ⟪(w : T.H),((T.U.P 0 * A - A * T.U.P 0) v : T.H)⟫_ℂ

theorem within (h : SYM T) (W : T.L) (w v : T.U.smooth) {g : Test} {ρ R : ℝ}
    (diamond : InDiamond ρ g) (large : 2*ρ < R) (p : 0 < R) {x : E4} (s : ‖x‖ ≤ R) :
    weak (T.momentumDensity 0) (T.field W g) w v (tr x (window R)) = action (T.field W g) w v := by
  rw [weak,h.stress_charge 0 W g _ ρ _ _ diamond (by linarith : 2*ρ + 4*R < 5*R) (translated p s)]
  rfl

theorem limit (h : SYM T) (P : Plateau m) (W : T.L) (w v : T.U.smooth) {g : Test}
    (k : HasCompactSupport g) :
    Tendsto (fun R => weak (T.momentumDensity 0) (T.field W g) w v (conv P.f (window R)))
      atTop (𝓝 (action (T.field W g) w v)) := by
  let V := T.momentumDensity 0
  let z := action (T.field W g) w v
  let J := weak V (T.field W g) w v
  obtain ⟨ρ,d⟩ := diamond k
  have a := adj_field h W g
  obtain ⟨l,e⟩ := kernel_weak h V a w v
  obtain ⟨C,c,b⟩ := e.bound
  have i : Integrable (fun x => ‖z‖ * ‖P.f x‖ + C * l1 fixed * (‖x‖^3 * ‖P.f x‖)) :=
    (P.f.integrable.norm.const_mul _).add ((P.f.integrable_pow_mul volume 3).const_mul _)
  let F := fun (R : ℝ) (x : E4) => P.f x * J (tr x (window R))
  have bound : ∀ᶠ R in atTop, ∀ᵐ x, ‖F R x‖ ≤
      ‖z‖ * ‖P.f x‖ + C * l1 fixed * (‖x‖^3 * ‖P.f x‖) := by
    filter_upwards [eventually_gt_atTop 0,eventually_gt_atTop (2*ρ)] with R p lar
    refine .of_forall fun x => ?_
    have cf := l1_nonneg fixed
    rw [show F R x = P.f x * J (tr x (window R)) from rfl,norm_mul,mul_comm]
    by_cases small : ‖x‖ ≤ R
    · have t : J (tr x (window R)) = z := within h W w v d lar p small
      rw [t]
      exact le_add_of_nonneg_right (by positivity)
    have le := b (tr x (window R))
    rw [l1_tr,norm p] at le
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    calc
      _ ≤ C * (R^3 * l1 fixed) * ‖P.f x‖ :=
        mul_le_mul_of_nonneg_right le (norm_nonneg _)
      _ = C * l1 fixed * (R^3 * ‖P.f x‖) := by ring
      _ ≤ _ := by have := le_of_not_ge small; gcongr
  have point : ∀ᵐ x, Tendsto (fun R => F R x) atTop (𝓝 (P.f x * z)) := by
    refine .of_forall fun x => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0,eventually_gt_atTop (2*ρ),eventually_ge_atTop ‖x‖]
      with R p big sm
    exact congrArg (P.f x * ·) (within h W w v d big p sm).symm
  have lim := tendsto_integral_filter_of_dominated_convergence (F := F) _
    (.of_forall fun R => (average h a V w v P.f (window R)).1.aestronglyMeasurable) bound i point
  rw [integral_mul_const,P.integral,one_mul] at lim
  exact lim.congr' (.of_forall fun R => (average h a V w v P.f (window R)).2)

theorem factor (h : SYM T) (P : Plateau m) (q : Silent (T := T) V (punctured m))
    (A : Module.End ℂ T.U.smooth) (w v : T.U.smooth) {R : ℝ} (p : 0 < R) :
    weak V A w v (conv P.f (window R)) =
    ((R^3 : ℝ) : ℂ) * ((∫ x, fixed x) * weak V A w v P.f) := by
  unfold weak
  rw [read_plateau h q,smul_mul_assoc,mul_smul_comm,integral p]
  simp only [LinearMap.sub_apply,LinearMap.smul_apply,Submodule.coe_smul,Submodule.coe_sub,
    inner_sub_right,inner_smul_right,mul_assoc,mul_sub]

theorem compare (J : ℝ → ℂ) {z a : ℂ} (t : Tendsto J atTop (𝓝 z))
    (f : ∀ R : ℝ, 0 < R → J R = ((R^3 : ℝ) : ℂ) * a) : z = 0 := by
  have lt : Tendsto (fun R : ℝ => 2*R) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  have u : Tendsto (fun R => (8 : ℂ)*J R) atTop (𝓝 z) := by
    refine (t.comp lt).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with R p
    dsimp only [Function.comp_apply]
    rw [f _ (by positivity),f _ p]
    push_cast
    ring
  have e : z = 8*z := tendsto_nhds_unique u (t.const_mul _)
  linear_combination (-1/7 : ℂ) * e

theorem commutes (h : SYM T) (hm : 0 < m)
    (q : Silent (T := T) (T.momentumDensity 0) (punctured m))
    (W : T.L) {g : Test} (k : HasCompactSupport g) :
    T.U.P 0 * T.field W g = T.field W g * T.U.P 0 := by
  obtain ⟨P⟩ := new_plateau hm
  apply sub_eq_zero.mp
  refine LinearMap.ext fun v => ext_inner_smooth fun w => ?_
  rw [LinearMap.zero_apply,Submodule.coe_zero,inner_zero_right]
  exact compare _ (limit h P W w v k) (fun _ p => factor h P q _ w v p)

end SectorGap.Windows

#print axioms SectorGap.Windows.limit
#print axioms SectorGap.Windows.commutes
