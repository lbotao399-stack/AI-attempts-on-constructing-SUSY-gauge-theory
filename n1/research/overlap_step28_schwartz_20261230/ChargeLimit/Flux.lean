import ChargeLimit.VacuumFunctional
import ChargeLimit.Covariance
import ChargeLimit.Radii

/-! Local vacuum flux is a constant distribution. No vanishing
condition on the vacuum is used in the proof, so this also applies to
a conserved current in a broken phase. -/
noncomputable section
open Paper MeasureTheory Filter Matrix Metric
open scoped InnerProductSpace
namespace ChargeLimit.Physical.Cells
variable {T : QuantumTheory} {z y : ℂ} (V : Kinematics T) (c : conserved T z y)

lemma act_field (a : X) (l : Paper.Field) (f : Test) (u : T.domain) :
    act V a 1 (T.field l f u) = T.field l (shiftBy a f) (act V a 1 u) := by
  apply Subtype.ext
  have he (x : X) :
      shiftBy a f (a + WithLp.toLp 2 (lorentz 1 *ᵥ x.ofLp)) = f x := by simp [lorentz_one]
  simpa only [act_val,covariance_one,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq,
    Finset.mem_univ,if_true] using V.covariant a 1 l f _ u (act V a 1 u) he rfl

lemma transport_one (a : X) (α : Fin 2) (n : ℕ) :
    transported V c a 1 α n = pull V a 1 (source c α n) := by
  simp [transported,Matrix.one_apply,ite_smul]

lemma anti_shift (a : X) (J : Op T) (l : Paper.Field) (f : Test) :
    anti V J (T.field l (shiftBy a f)) = anti V (pull V a 1 J) (T.field l f) := by
  have he (u : T.domain) : act V a 1 (pull V a 1 J u) = J (act V a 1 u) :=
    act_undo V a 1 _
  have h : act V a 1 (δ (pull V a 1 J) (T.field l f) (-1) (vacuum V)) =
      δ J (T.field l (shiftBy a f)) (-1) (vacuum V) := by
    simp only [δ,LinearMap.sub_apply,Module.End.mul_apply,LinearMap.smul_apply,map_sub,map_smul,
      he,act_field,fixed]
  change ⟪(vacuum V:T.H),(δ J (T.field l (shiftBy a f)) (-1) (vacuum V):T.H)⟫_ℂ =
    ⟪(vacuum V:T.H),(δ (pull V a 1 J) (T.field l f) (-1) (vacuum V):T.H)⟫_ℂ
  rw [← h,act_val]
  exact ((congrArg (fun x => ⟪x,T.poincare a 1
    (δ (pull V a 1 J) (T.field l f) (-1) (vacuum V))⟫_ℂ)
    (V.vacuum_invariant a 1)).symm.trans ((T.poincare a 1).inner_map_map _ _))

lemma shift_stable (α : Fin 2) (l : Paper.Field) (hl : parity l = true)
    (a : X) {f : Test} (hf : HasCompactSupport (⇑f)) :
    ∀ᶠ n in atTop, anti V (source c α n) (T.field l (shiftBy a f)) =
      anti V (source c α n) (T.field l f) := by
  filter_upwards [spin_law V c a 1 α l f hf] with n hn
  rw [hl,transport_one] at hn
  rw [anti_shift]
  exact congrArg (expectation V) hn.symm

lemma anti_stable (α : Fin 2) (l : Paper.Field) (hl : parity l = true)
    {f : Test} {N : ℕ} (hf : f ∈ supported N) :
    ∀ᶠ n in atTop, anti V (source c α (innerIndex N)) (T.field l f) =
      anti V (source c α n) (T.field l f) := by
  filter_upwards [field_at V (direct c α) l hf] with n hn
  rw [hl] at hn
  exact congrArg (expectation V) hn

lemma fixed_shift (α : Fin 2) (l : Paper.Field) (hl : parity l = true)
    {f : Test} {N : ℕ} (hf : f ∈ supported N) {a : X} (ha : ‖a‖ ≤ N) :
    anti V (source c α (innerIndex (N+N))) (T.field l (shiftBy a f)) =
    anti V (source c α (innerIndex (N+N))) (T.field l f) := by
  have hk : shiftBy a f ∈ supported (N+N) := by
    unfold supported
    simp only [Set.mem_setOf_eq,Nat.cast_add]
    exact shiftBy_support ha hf
  obtain ⟨n,hn,hn',he⟩ := ((anti_stable V c α l hl hk).and
    ((anti_stable V c α l hl (supported.mono hf (Nat.le_add_right _ N))).and
      (shift_stable V c α l hl a (supported.compact hf)))).exists
  exact hn.trans (he.trans hn'.symm)

/-- The step from a finite sample to all compact tests only uses
translation invariance for bounded translates. -/
theorem field_balance (W : IsWightman T) (α : Fin 2) (l : Paper.Field) (hl : parity l = true)
    {f g : Test} (hf : HasCompactSupport (⇑f)) (hg : HasCompactSupport (⇑g)) :
    ∀ᶠ n in atTop, (∫ x, g x) * anti (kin W) (source c α n) (T.field l f) =
      (∫ x, f x) * anti (kin W) (source c α n) (T.field l g) := by
  obtain ⟨b,hb⟩ := supported.exists hf
  obtain ⟨d,hd⟩ := supported.exists hg
  let N := max b d
  have hf' : f ∈ supported N := supported.mono hb (le_max_left _ _)
  have hg' : g ∈ supported N := supported.mono hd (le_max_right _ _)
  let m := innerIndex (N+N)
  have hj := current_adj (kin W) z y 3 (Fin.castAdd 2 α) (standard m)
  have h := balance (r:=(N:ℝ)) (f:=f) (g:=g) (observe W hj l) hf' hg'
    (fun _ ha => fixed_shift (kin W) c α l hl hf' ha)
    (fun _ ha => fixed_shift (kin W) c α l hl hg' ha)
  filter_upwards [anti_stable (kin W) c α l hl (supported.mono hf' (Nat.le_add_right _ N)),
    anti_stable (kin W) c α l hl (supported.mono hg' (Nat.le_add_right _ N))] with n h₁ h₂
  rw [← h₁,← h₂]
  exact h

theorem odd_zero_mass (W : IsWightman T) (α : Fin 2) {F : Test → Op T} (h : OddForm T F)
    {f : Test} (hf : HasCompactSupport (⇑f)) (hz : (∫ x, f x) = 0) :
    ∀ᶠ n in atTop, anti (kin W) (source c α n) (F f) = 0 := by
  induction h generalizing f with
  | zero => simp
  | field l hl =>
    filter_upwards [field_balance c W α l hl hf (tile_compact standard)] with n hn
    simpa only [tile_integral,hz,one_mul,zero_mul] using hn
  | add _ _ ih ik =>
    filter_upwards [ih hf hz,ik hf hz] with n h₁ h₂
    simp only [map_add,h₁,h₂,add_zero]
  | smul z _ ih =>
    filter_upwards [ih hf hz] with n hn
    simp only [map_smul,hn,smul_zero]
  | conj _ ih =>
    have hm : HasCompactSupport (⇑(mirror f)) := by
      unfold HasCompactSupport
      rwa [mirror_support]
    exact ih hm (by rw [mirror_mass,hz,star_zero])

end ChargeLimit.Physical.Cells
