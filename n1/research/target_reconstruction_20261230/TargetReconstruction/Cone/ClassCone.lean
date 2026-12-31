import TargetReconstruction.Cone.ClassConeWard
import TargetReconstruction.ConeFromCharges.Algebra

/-! The charge inequality and the heat semigroup on the class span. -/

namespace TargetReconstruction.Cone
open Complex Filter Paper Function
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
noncomputable section
namespace ClassSpace
open PointModel
attribute [local instance] Model.normed Model.inner Model.complete

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
    {d : Fin 4 → Module.End ℂ V} (M : Model o G d) {X : Set (List Space)}

variable {δ : Fin 2 → Module.End ℂ V} {j : (Field → ℂ) →ₗ[ℂ] V} {z y w : ℂ}
    (l : LabelLaws G j d δ (fun α => o.adjointVariation (δ α)) z y w)
    (v : ∀ D, IsVar o δ D → VarLaws o G d D)

include l v in
lemma anti (A : Generators M) (P : Charges M X δ) (α β : Fin 2) {a : M.H} (ha : a ∈ domain M X) :
    P.Q α (P.R β a) + P.R β (P.Q α a) =
      (2:ℂ) • ∑ μ, (sigma μ α β * phase μ) • A.D μ a := by
  obtain ⟨_,c,b,hb,rfl⟩ := represent M ha
  simp only [map_sum,map_smul,← Finset.sum_add_distrib,← smul_add,Finset.smul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := anti_word M l v A P α β (u := pv (b i)) (x := px (b i)) (by rw [unpack]; exact hb i)
  rw [unpack] at h
  rw [h,smul_comm,Finset.smul_sum]
  simp only [Finset.smul_sum,smul_comm (c i)]

include l v in
lemma gram_charge (A : Generators M) (P : Charges M X δ) {a : M.H} (ha : a ∈ domain M X) (α β : Fin 2) :
    ⟪P.R α a,P.R β a⟫_ℂ + ⟪P.Q β a,P.Q α a⟫_ℂ =
      2 * ∑ μ, sigma μ α β * ⟪a,phase μ • A.D μ a⟫_ℂ := by
  have hQ := invariant M (X := X) (L := P.Q α) (fun b hb => by rw [P.q _ _ hb]; exact vary_mem M _ _ hb) a ha
  have hR := invariant M (X := X) (L := P.R β) (fun b hb => by rw [P.adj _ _ hb]; exact vary_mem M _ _ hb) a ha
  have e := congrArg (conj : ℂ → ℂ) (P.pair β hQ ha)
  simp only [inner_conj_symm] at e
  rw [P.pair _ ha hR,← e,← inner_add_right,anti M l v A P _ _ ha]
  simp only [inner_smul_right,inner_sum,mul_assoc]

lemma spin (m : Fin 4 → ℂ) (q a : Fin 2 → M.H)
    (h : ∀ α β, ⟪a α,a β⟫_ℂ + ⟪q β,q α⟫_ℂ = 2 * ∑ μ, sigma μ α β * m μ)
    (n : Fin 3 → ℝ) (hn : ∑ i, n i ^ 2 = 1) :
    0 ≤ (m 3).re + ∑ i : Fin 3, n i * (m i.castSucc).re := by
  have e : 0 ≤ (m 3).re ∧ (m 0).re ^ 2 + (m 1).re ^ 2 + (m 2).re ^ 2 ≤ (m 3).re ^ 2 := by
    apply cone_real
    intro x y s
    simpa [Complex.mul_re,Complex.mul_im,pow_two] using form_nonneg m a q h x y s
  have z := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ n (fun i => (m i.castSucc).re)
  rw [hn,one_mul] at z
  have p : (∑ i : Fin 3, (m i.castSucc).re ^ 2) ≤ (m 3).re ^ 2 := by rw [Fin.sum_univ_three]; exact e.2
  nlinarith [z.trans p,e.1]

variable {M} (A : Generators M)

lemma heat_mem (h : Past X) (s : ℝ) (hs : 0 ≤ s) : ∀ x ∈ domain M X, M.heat s x ∈ domain M X := by
  apply invariant M (L := (M.heat s).toLinearMap)
  intro a ha
  change M.heat s (M.vec a) ∈ _
  rw [M.heat_vec s hs _ ha.1]
  refine gen M ⟨ready_back ha.1 hs,?_⟩
  simpa only [places,shift,List.map_map,comp_def] using h _ ha.2 s hs

lemma heat_comm (s : ℝ) (hs : 0 ≤ s) (μ : Fin 4) {x : M.H} (hx : x ∈ domain M X) :
    M.heat s (A.D μ x) = A.D μ (M.heat s x) := by
  obtain ⟨_,c,w,hw,rfl⟩ := represent M hx
  simp only [map_sum,map_smul]
  refine Finset.sum_congr rfl fun i _ => congrArg (c i • ·) ?_
  rw [M.heat_vec s hs _ (hw i).1,A.act _ _ (hw i).1,A.act _ (shift (-(s • axis 3)) (w i)) (ready_back (hw i).1 hs)]
  conv_rhs => rw [moved,diff_pack]
  rw [diff,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [M.heat_vec s hs _ (ready_set (hw i).1 j _),updated,move_pack]

lemma heat_deriv (s : ℝ) (hs : 0 ≤ s) {x : M.H} (hx : x ∈ domain M X) :
    HasDerivWithinAt (fun t => M.heat t x) (-(A.D 3 (M.heat s x))) (Set.Ici s) s := by
  obtain ⟨_,c,w,hw,rfl⟩ := represent M hx
  simp only [map_sum,map_smul,← Finset.sum_neg_distrib,← smul_neg]
  apply HasDerivWithinAt.fun_sum
  intro i _
  apply HasDerivWithinAt.const_smul
  have e : Ready (shift ((0-s) • axis 3) (w i)) := by
    rw [zero_sub,neg_smul]; exact ready_back (hw i).1 hs
  have hd := (diff_at M 3 e).comp_const_sub 0 s
  simp only [zero_sub,neg_smul] at hd
  rw [M.heat_vec s hs _ (hw i).1,A.act _ (shift (-(s • axis 3)) (w i)) (ready_back (hw i).1 hs)]
  exact hd.hasDerivWithinAt.congr (fun t ht => M.heat_vec t (hs.trans ht) _ (hw i).1)
    (M.heat_vec s hs _ (hw i).1)

def op (X : Set (List Space)) (μ : Fin 4) : Module.End ℂ (domain M X) :=
  (A.D μ).restrict (preserve A μ)

def mom (X : Set (List Space)) (i : Fin 3) : Module.End ℂ (domain M X) := -I • op A X i.castSucc

def T (h : Past X) (s : ℝ) : Module.End ℂ (domain M X) :=
  (M.heat (max s 0)).toLinearMap.restrict (heat_mem h _ (le_max_right _ _))

lemma Tval (h : Past X) (s : ℝ) (hs : 0 ≤ s) (x : domain M X) :
    (T h s x : M.H) = M.heat s x := by
  change M.heat (max s 0) _ = _
  rw [max_eq_left hs]
  rfl

lemma Tderiv (h : Past X) (x : domain M X) (s : ℝ) (hs : 0 ≤ s) :
    HasDerivWithinAt (fun t => T h t x) (-(op A X 3 (T h s x))) (Set.Ici s) s := by
  have hd : HasDerivWithinAt (fun t => (T h t x : M.H)) (↑(-(op A X 3 (T h s x))) : M.H) (Set.Ici s) s := by
    change HasDerivWithinAt _ (-(A.D 3 (T h s x))) _ _
    rw [Tval h s hs]
    exact (heat_deriv A s hs x.2).congr (fun t ht => Tval h t (hs.trans ht) x) (Tval h s hs x)
  rw [hasDerivWithinAt_iff_tendsto_slope,Topology.IsInducing.subtypeVal.tendsto_nhds_iff]
  rw [hasDerivWithinAt_iff_tendsto_slope] at hd
  convert hd using 1
  funext t
  simp [slope_def_module]

lemma momval (i : Fin 3) (x : domain M X) :
    (mom A X i x : M.H) = -I • A.D i.castSucc x := rfl

lemma opval (μ : Fin 4) (x : domain M X) : (op A X μ x : M.H) = A.D μ x := rfl

lemma abstract_bound (alg : ConeAlgebraNode) (r : RightAngles o G) (h : Past X)
    (hp : ∀ n : Fin 3 → ℝ, ∑ i, n i ^ 2 = 1 → ∀ x : domain M X,
      0 ≤ (⟪x,op A X 3 x + ∑ i, (n i : ℂ) • mom A X i x⟫_ℂ).re) : Bound A X := by
  have e := alg (domain M X) (op A X 3) (mom A X) (T h)
  have k : ∀ x : domain M X, ∑ i, ‖mom A X i x‖ ^ 2 ≤ ‖op A X 3 x‖ ^ 2 := by
    refine e ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (Tderiv A h) hp
    · intro x y
      exact symmetry A r 3 x.2 y.2
    · intro i x y
      have p := symmetry A r i.castSucc x.2 y.2
      rw [dual,if_neg (show i.castSucc ≠ (3 : Fin 4) from Fin.castSucc_ne_last i),LinearMap.neg_apply,inner_neg_right] at p
      rw [Submodule.coe_inner,Submodule.coe_inner,momval,momval,inner_smul_left,inner_smul_right,p,map_neg,conj_I]
      ring
    · intro i
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      simp only [Module.End.mul_apply,opval,momval,map_smul,commute A r 3 i.castSucc x.2]
    · intro i j
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      simp only [Module.End.mul_apply,momval,map_smul,commute A r i.castSucc j.castSucc x.2]
    · apply LinearMap.ext
      intro x
      apply Subtype.ext
      rw [Tval h 0 le_rfl,M.heat_zero]
      rfl
    · intro s hs t ht
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      rw [Module.End.mul_apply,Tval h _ (add_nonneg hs ht),Tval h _ hs,Tval h _ ht,M.heat_add _ hs _ ht]
      rfl
    · intro s hs
      constructor
      · apply LinearMap.ext
        intro x
        apply Subtype.ext
        simp only [Module.End.mul_apply,Tval h _ hs,opval,heat_comm A _ hs _ x.2]
      · intro i
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        simp only [Module.End.mul_apply,Tval h _ hs,momval,map_smul,heat_comm A _ hs _ x.2]
    · intro s hs x
      change ‖(T h s x : M.H)‖ ≤ ‖(x : M.H)‖
      rw [Tval h _ hs]
      simpa using (M.heat s).le_of_opNorm_le (M.heat_norm s hs) x
    · intro s hs x y
      rw [Submodule.coe_inner,Submodule.coe_inner,Tval h _ hs,Tval h _ hs,M.heat_symm _ hs]
  intro x hx
  have p := k ⟨x,hx⟩
  change (∑ i, ‖(mom A X i ⟨x,hx⟩ : M.H)‖ ^ 2) ≤ ‖(op A X 3 ⟨x,hx⟩ : M.H)‖ ^ 2 at p
  simpa only [momval,opval,norm_smul,norm_neg,norm_I,one_mul] using p

end ClassSpace
open ClassSpace
attribute [local instance] Model.normed Model.inner Model.complete

/-- N14. On a class of words the Ward identity gives the adjoint charges and hence the cone. -/
theorem classCone_of (W : WordsNode) : ConeAlgebraNode → ClassConeNode := by
  -- The parity signs follow directly from the central right angle.
  clear W
  intro alg V _ _ o j d δ z y w G r l v model X h ward
  obtain ⟨M⟩ := model
  obtain ⟨A⟩ := generators M r
  obtain ⟨P⟩ := charges M r ward
  apply (cone_iff A r).mpr
  apply abstract_bound A alg r h
  intro n hn x
  have p := spin M _ _ _ (gram_charge M l v A P x.2) n hn
  have e (i : Fin 3) : phase i.castSucc = -I := if_neg (Fin.castSucc_ne_last i)
  have z3 : phase 3 = 1 := if_pos rfl
  simp only [z3,e,one_smul] at p
  rw [inner_add_right,inner_sum,Complex.add_re,Complex.re_sum]
  simp only [inner_smul_right,Submodule.coe_inner,momval,opval]
  simpa [Complex.mul_re,inner_smul_right] using p

end
end TargetReconstruction.Cone
