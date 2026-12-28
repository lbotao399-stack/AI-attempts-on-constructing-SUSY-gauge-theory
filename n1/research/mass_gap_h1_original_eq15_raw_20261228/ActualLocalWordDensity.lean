import XuGap.CenteredLocal
import XuGap.ContinuumDomain
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace
namespace XuGap
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {R : UnitResolution H} (F : ContinuumFields R ι)

def actualLocalWord (w : List (F.fields univ)) : CoreField R.smooth :=
  match w with
  | [] => ⟨1,1,fun _ _ => rfl⟩
  | a :: w => a.val.product (actualLocalWord w)

theorem actualLocalWord_vacuum (w : List (F.fields univ)) :
    (actualLocalWord F w).act F.vacuum=F.word w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change a.val.act ((actualLocalWord F w).act F.vacuum)=a.val.act (F.word w)
    rw [ih]

def actualCoreField_add (A B : CoreField R.smooth) : CoreField R.smooth where
  act := A.act+B.act
  back := A.back+B.back
  formal x y := by simp only [LinearMap.add_apply,Submodule.coe_add,inner_add_left,inner_add_right,A.formal,B.formal]

def actualCoreField_scale (c : ℂ) (A : CoreField R.smooth) : CoreField R.smooth where
  act := c • A.act
  back := star c • A.back
  formal x y := by
    simp only [LinearMap.smul_apply,Submodule.coe_smul,inner_smul_left,inner_smul_right,A.formal,starRingEnd_self_apply]
    rfl

def actualLocalKet (A : CoreField R.smooth) : LocalKet R.smooth :=
  ⟨A.act,A.act,A.back⟩

omit [CompleteSpace H] in
theorem actualLocalKet_formal (A : CoreField R.smooth) (u v : R.smooth) :
    ⟪(u:H),(A.act v:H)⟫_ℂ=⟪(A.back u:H),(v:H)⟫_ℂ := by
  rw [← inner_conj_symm _ (A.act v:H),A.formal,inner_conj_symm]

def actualLocalCoreSpan : Set (CoreField R.smooth) :=
  {A | ∃ ws : List (List (F.fields univ)), ∀ B : Module.End ℂ R.smooth,
    (∀ w ∈ ws, Commute B (actualLocalWord F w).act) → Commute B A.act}

theorem actualLocalCoreSpan_exists (v : R.smooth) (h : v∈F.generated) :
    ∃ A ∈ actualLocalCoreSpan F, A.act F.vacuum=v := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w,rfl⟩ := hx
    exact ⟨actualLocalWord F w,⟨[w],fun B hB => hB w (by simp)⟩,actualLocalWord_vacuum F w⟩
  | zero =>
    refine ⟨actualCoreField_scale 0 (actualLocalWord F []),?_,?_⟩
    · refine ⟨[],fun B hB => ?_⟩
      change Commute B (0 • (actualLocalWord F []).act)
      rw [zero_smul]
      exact Commute.zero_right B
    · change (0 • (actualLocalWord F []).act) F.vacuum=0
      rw [zero_smul,LinearMap.zero_apply]
  | add x y _ _ hx hy =>
    obtain ⟨A,hA,ha⟩ := hx
    obtain ⟨B,hB,hb⟩ := hy
    obtain ⟨wa,hA⟩ := hA
    obtain ⟨wb,hB⟩ := hB
    exact ⟨actualCoreField_add A B,⟨wa++wb,fun C hC => (hA C (fun w hw => hC w (List.mem_append_left wb hw))).add_right (hB C (fun w hw => hC w (List.mem_append_right wa hw)))⟩,
      by change A.act F.vacuum+B.act F.vacuum=x+y; rw [ha,hb]⟩
  | smul c x _ hx =>
    obtain ⟨A,hA,ha⟩ := hx
    obtain ⟨ws,hA⟩ := hA
    exact ⟨actualCoreField_scale c A,⟨ws,fun B hB => (hA B hB).smul_right c⟩,
      by change c • A.act F.vacuum=c • x; rw [ha]⟩

theorem actualLocalWord_commute (B : Module.End ℂ R.smooth) (w : List (F.fields univ))
    (h : ∀ a ∈ w, Commute B a.val.act) : Commute B (actualLocalWord F w).act := by
  induction w with
  | nil => exact Commute.one_right B
  | cons a w ih =>
    change Commute B (a.val.act*(actualLocalWord F w).act)
    exact (h a (by simp)).mul_right (ih (fun a ha => h a (by simp [ha])))

theorem actualLocalCoreSpan_eventual (A : CoreField R.smooth) (hA : A∈actualLocalCoreSpan F)
    (B : ℕ→Module.End ℂ R.smooth)
    (h : ∀ a : F.fields univ, ∀ᶠ n in atTop, Commute (B n) a.val.act) :
    ∀ᶠ n in atTop, Commute (B n) A.act := by
  obtain ⟨ws,hw⟩ := hA
  have hw' (w : List (F.fields univ)) : ∀ᶠ n in atTop, Commute (B n) (actualLocalWord F w).act := by
    induction w with
    | nil => exact Eventually.of_forall fun n => Commute.one_right (B n)
    | cons a w ih =>
      filter_upwards [h a,ih] with n ha hb
      exact ha.mul_right hb
  have ht : ∀ᶠ n in atTop, ∀ w∈ws, Commute (B n) (actualLocalWord F w).act := by
    clear hw
    induction ws with
    | nil => simp
    | cons w ws ih =>
      filter_upwards [hw' w,ih] with n hn hp
      intro u hu
      rcases List.mem_cons.mp hu with rfl|hu
      · exact hn
      · exact hp u hu
  exact ht.mono fun n hn => hw (B n) hn

theorem actualLocalCoreSpan_dense (hc : F.cyclic) (v : R.smooth) (p : ℕ) :
    ∃ a : ℕ→CoreField R.smooth, (∀ n, a n∈actualLocalCoreSpan F) ∧
      Tendsto (fun n => R.pieces.p p ((a n).act F.vacuum-v)) atTop (𝓝 0) := by
  obtain ⟨u,hu⟩ := hc v p
  choose a ha hEq using fun n => actualLocalCoreSpan_exists F (u n).val (u n).property
  exact ⟨a,ha,hu.congr' (Eventually.of_forall fun n => by
    change R.pieces.p p ((u n).val-v)=R.pieces.p p ((a n).act F.vacuum-v)
    rw [hEq])⟩

theorem actualLocalCoreSpan_eventual_uniform {P : Type*}
    (A : CoreField R.smooth) (hA : A∈actualLocalCoreSpan F)
    (B : ℕ→P→Module.End ℂ R.smooth)
    (h : ∀ a : F.fields univ, ∀ᶠ n in atTop, ∀ x, Commute (B n x) a.val.act) :
    ∀ᶠ n in atTop, ∀ x, Commute (B n x) A.act := by
  obtain ⟨ws,hw⟩ := hA
  have hw' (w : List (F.fields univ)) :
      ∀ᶠ n in atTop, ∀ x, Commute (B n x) (actualLocalWord F w).act := by
    induction w with
    | nil => exact Eventually.of_forall fun n x => Commute.one_right (B n x)
    | cons a w ih =>
      filter_upwards [h a,ih] with n ha hb
      exact fun x => (ha x).mul_right (hb x)
  have ht : ∀ᶠ n in atTop, ∀ w∈ws, ∀ x, Commute (B n x) (actualLocalWord F w).act := by
    clear hw
    induction ws with
    | nil => simp
    | cons w ws ih =>
      filter_upwards [hw' w,ih] with n hn hp
      intro u hu
      rcases List.mem_cons.mp hu with rfl|hu
      · exact hn
      · exact hp u hu
  exact ht.mono fun n hn x => hw (B n x) (fun w hw => hn w hw x)

#print axioms XuGap.actualLocalCoreSpan_eventual_uniform
#print axioms XuGap.actualLocalWord_commute
#print axioms XuGap.actualLocalCoreSpan_eventual
#print axioms XuGap.actualLocalCoreSpan_dense
#print axioms XuGap.actualLocalWord_vacuum
#print axioms XuGap.actualLocalKet_formal
#print axioms XuGap.actualLocalCoreSpan_exists
end XuGap
