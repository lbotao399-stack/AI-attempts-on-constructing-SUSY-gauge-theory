import SectorGap.Locality
import SectorGap.OneLetter
import SectorGap.Alternating

/-!
# A one-field growth test for the registered ambient net

Each bound is for a single compactly smeared parity component,
a single initial polynomial state and its alternating words. The
constant and onset may depend on both, with no joint bound for
a separated pair.
-/

noncomputable section
open GoT GoT.Ward XuGap Set GoT.WardLib.ModelCharges GoT.WardLib.ModelPinned
open scoped InnerProductSpace ComplexConjugate
namespace SectorGap.WordRange
open GraphPair Pure

variable {T : Theory} (h : SYM T) (M : Model T)

def Powers (T : Theory) : Prop :=
  ∀ (p : Bool) (V : T.L) (z : ℂ) (f : Test), HasCompactSupport ⇑f →
    ∀ x ∈ T.localVectors, Defect.Growth (positive T p V z f) x

def Alternating (T : Theory) : Prop :=
  ∀ (p : Bool) (V : T.L) (z : ℂ) (f : Test), HasCompactSupport ⇑f →
    ∀ x ∈ T.localVectors, Defect.Alternating (back T p V z f * act T p V z f) x

include h in
theorem powers (t : Alternating T) : Powers T := by
  intro p V z f hf x hx
  refine Defect.shifted ?_ (t p V z f hf x hx)
  intro y w
  have u (v b : T.U.smooth) :
      ⟪back T p V z f (act T p V z f v),b⟫_ℂ =
        ⟪act T p V z f v,act T p V z f b⟫_ℂ :=
    (formal h p V z f b (act T p V z f v)).symm
  rw [Module.End.mul_apply,Module.End.mul_apply,u]
  conv_rhs => rw [← inner_conj_symm,u,inner_conj_symm]

theorem closed_field (V : T.L) {f : Test} (hf : HasCompactSupport ⇑f)
    {x : T.U.smooth} (hx : x ∈ T.localVectors) : T.field V f x ∈ T.localVectors := by
  induction hx using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨l,hl,rfl⟩ := hw
    apply Submodule.subset_span
    refine ⟨(V,f)::l,?_,?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl|e
      · exact hf
      · exact hl u e
    · rw [List.map_cons,List.prod_cons,Module.End.mul_apply]
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add v w _ _ a b => rw [map_add]; exact Submodule.add_mem _ a b
  | smul r v _ a => rw [map_smul]; exact Submodule.smul_mem _ r a

theorem closed_positive (p : Bool) (V : T.L) (z : ℂ) {f : Test} (hf : HasCompactSupport ⇑f)
    {x : T.U.smooth} (hx : x ∈ T.localVectors) :
    positive T p V z f x ∈ T.localVectors := by
  have m : act T p V z f x ∈ T.localVectors := by
    rw [act,LinearMap.add_apply,LinearMap.smul_apply,Module.End.one_apply]
    exact T.localVectors.add_mem (closed_field _ hf hx) (T.localVectors.smul_mem _ hx)
  rw [positive,LinearMap.add_apply,Module.End.one_apply,Module.End.mul_apply,
    back,LinearMap.add_apply,LinearMap.smul_apply,Module.End.one_apply]
  exact T.localVectors.add_mem hx (T.localVectors.add_mem
    (closed_field _ (compact_cj hf) m) (T.localVectors.smul_mem _ m))

include h in
theorem form (p : Bool) (V : T.L) (z : ℂ) (f : Test) (x y : T.U.smooth) :
    ⟪positive T p V z f x,y⟫_ℂ =
      ⟪x,y⟫_ℂ + ⟪act T p V z f x,act T p V z f y⟫_ℂ := by
  rw [positive,LinearMap.add_apply,Module.End.mul_apply,Module.End.one_apply,inner_add_left]
  exact congrArg (⟪x,y⟫_ℂ + ·) (formal h p V z f y (act T p V z f x)).symm

include h in
theorem single (g : Powers T) (p : Bool) (V : T.L) (z : ℂ) {f : Test}
    (hf : HasCompactSupport ⇑f) : Defect.Single T.localVectors (positive T p V z f) := by
  have sym (x y : T.U.smooth) : ⟪positive T p V z f x,y⟫_ℂ = ⟪x,positive T p V z f y⟫_ℂ := by
    rw [form h]
    conv_rhs => rw [← inner_conj_symm,form h]
    rw [map_add,inner_conj_symm,inner_conj_symm]
  refine ⟨sym,fun x => ?_,fun _ hx => closed_positive p V z hf hx,g p V z f hf⟩
  rw [← sym,form h,Complex.add_re,Defect.self_re,Defect.self_re]
  exact le_add_of_nonneg_right (sq_nonneg _)

include h M in
theorem commute (p q : Bool) (V W : T.L) (z w : ℂ) {f g : Test}
    (hf : HasCompactSupport ⇑f) (hg : HasCompactSupport ⇑g)
    (sp : apart (tsupport f) (tsupport g)) :
    Commute (positive T p V z f) (positive T q W w g) := by
  let X := den (smeared M p V z f) false
  let Y := den (smeared M q W w g) false
  have eq : X*Y = Y*X :=
    (den_local (local_smear M.Z.fields (p,lab T V z) hf) false).spacelike
      (den_local (local_smear M.Z.fields (q,lab T W w) hg) false) sp
  change _ * _ = _ * _
  apply LinearMap.ext
  intro v
  have e := DFunLike.congr_fun eq (raise M v)
  unfold X Y at e
  simp only [Module.End.mul_apply,positive_eq h M p V z hf,positive_eq h M q W w hg] at e
  exact Subtype.ext (congrArg (fun u : M.J.resolution.smooth => (u:T.H)) e)

include h M in
theorem moments_of_powers (t : Powers T) : Moments T := by
  intro p q V W z w f g hf hg sp
  apply ((controlled_positive h p V z f).mul (controlled_positive h q W w g)).test h
  apply Defect.product_dense (single h t p V z hf) (single h t q W w hg)
    (commute h M p q V W z w hf hg sp)
  apply (LocalCore.total_of_sym h).mono
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨⟨x,hx⟩,rfl⟩

end SectorGap.WordRange
#print axioms SectorGap.WordRange.powers
#print axioms SectorGap.WordRange.closed_positive
#print axioms SectorGap.WordRange.single
#print axioms SectorGap.WordRange.commute
#print axioms SectorGap.WordRange.moments_of_powers
