import FreeReflectionPoints
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Constructions.Pi

/-! The actual unorded/ordered boundary matters: real reflection is a
change of variables on the joint test integral. On a noninjective tuple
the product of strictly time separated test profiles is zero; no
reflection equality of a coincident point kernel is needed. -/
noncomputable section
open MeasureTheory Set LatticeGap LatticeDag.FieldNodes
open scoped BigOperators ComplexConjugate
namespace LinearJets.RadialGaussian

theorem flip_component (x:E4) (i:Fin 4) :
    flip x i=if i=0 then -x i else x i := by
  by_cases h:i=0
  · subst i
    simp [flip,e0,EuclideanSpace.single]
    ring
  · simp [flip,e0,EuclideanSpace.single,h]

theorem flip_twice_native (x:E4):flip (flip x)=x := by
  ext i
  rw [flip_component,flip_component]
  split <;> simp

def flipNativeIso : E4 ≃ₗᵢ[ℝ] E4 where
  toLinearEquiv:=
    { toFun:=flip
      invFun:=flip
      left_inv:=flip_twice_native
      right_inv:=flip_twice_native
      map_add':=by
        intro x y
        ext i
        simp only [flip_component]
        split <;> simp
      map_smul':=by
        intro c x
        ext i
        simp only [flip_component]
        split <;> simp [mul_comm] }
  norm_map':=by
    intro x
    rw [←sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simp only [EuclideanSpace.real_norm_sq_eq]
    apply Finset.sum_congr rfl
    intro i _
    rw [flip_component]
    split <;> simp

def tupleFlip (k:ℕ) : (Fin k→E4) ≃ₜ (Fin k→E4) where
  toEquiv:=
    { toFun:=fun x=>flip∘x∘Fin.revPerm
      invFun:=fun x=>flip∘x∘Fin.revPerm
      left_inv:=by intro x; funext i; simp [Function.comp_apply,flip_twice_native]
      right_inv:=by intro x; funext i; simp [Function.comp_apply,flip_twice_native] }
  continuous_toFun:=continuous_pi fun i=>flipNativeIso.continuous.comp (continuous_apply _)
  continuous_invFun:=continuous_pi fun i=>flipNativeIso.continuous.comp (continuous_apply _)

theorem tupleFlip_volume (k:ℕ) : MeasurePreserving (tupleFlip k) := by
  let a:= (fun x:Fin k→E4=>fun i=>flip (x i))
  let b:= (fun x:Fin k→E4=>x∘Fin.revPerm)
  have ha:MeasurePreserving a:=volume_preserving_pi
    (fun i:Fin k=>LinearIsometryEquiv.measurePreserving flipNativeIso)
  have hb:MeasurePreserving b:=volume_measurePreserving_piCongrLeft E4 Fin.revPerm
  exact hb.comp ha

theorem reflected_support {f g:Test} (h:∀ x,g (flip x)=conj(f x)) :
    tsupport g=flipNativeIso.toHomeomorph ⁻¹' tsupport f := by
  have e:support g=flipNativeIso.toHomeomorph ⁻¹' support f := by
    ext x
    change g x≠0 ↔ f (flip x)≠0
    have a:=h (flip x)
    rw [flip_twice_native] at a
    rw [a]
    simp
  unfold tsupport
  rw [e,←flipNativeIso.toHomeomorph.preimage_closure]

theorem tuple_reflected_ordered {k:ℕ} (f g:Fin k→Test)
    (hf:TimeOrdered f) (h:∀ i x,g i (flip x)=conj(f (Fin.revPerm i) x)) :
    TimeOrdered g := by
  constructor
  · intro i
    have e:=reflected_support (h i)
    change IsCompact (tsupport (g i))
    rw [e]
    exact flipNativeIso.toHomeomorph.isCompact_preimage (hf.1 _).isCompact
  · intro i j ij x hx y hy
    have a:flip x∈tsupport (f (Fin.revPerm i)):=by simpa [reflected_support (h i)] using hx
    have b:flip y∈tsupport (f (Fin.revPerm j)):=by simpa [reflected_support (h j)] using hy
    have r:Fin.revPerm j<Fin.revPerm i:=by simpa using ij
    have e:=hf.2 _ _ r _ b _ a
    simpa [flip_component,neg_lt_neg_iff] using e

theorem profile_product_zero_noninj {k:ℕ} (f:Fin k→Test) (hf:TimeOrdered f)
    (x:Fin k→E4) (hx:¬Function.Injective x): ∏ i,f i (x i)=0 := by
  classical
  by_contra h
  have nz:∀ i,f i (x i)≠0:=fun i hi=>h (Finset.prod_eq_zero (Finset.mem_univ i) hi)
  apply hx
  intro i j e
  rcases lt_trichotomy i j with lt|eq|gt
  · have v:=hf.2 i j lt (x i) (subset_closure (nz i)) (x j) (subset_closure (nz j))
    rw [e] at v
    exact False.elim (lt_irrefl _ v)
  · exact eq
  · have v:=hf.2 j i gt (x j) (subset_closure (nz j)) (x i) (subset_closure (nz i))
    rw [e] at v
    exact False.elim (lt_irrefl _ v)

/-- Exact joint change-of-variables, actual GLabels and starLabel. -/
theorem reflected_tuple_value (H:CovariancePacketRelation) (E:CovarianceExchange)
    {k:ℕ} (V W:Fin k→Label) (f g:Fin k→Test) (hf:TimeOrdered f)
    (hv:∀ i,W i=starLabel (V (Fin.revPerm i)))
    (hfg:∀ i x,g i (flip x)=conj(f (Fin.revPerm i) x)) :
    SLabels k W g=conj(SLabels k V f) := by
  have hg:=tuple_reflected_ordered f g hf hfg
  rw [labels_kernel _ _ _ hg,labels_kernel _ _ _ hf,←integral_conj]
  rw [←(tupleFlip_volume k).integral_comp (tupleFlip k).measurableEmbedding]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  change GLabels k (flip∘x∘Fin.revPerm) W * (∏ i,g i (flip (x (Fin.revPerm i))))=
    conj (GLabels k x V*(∏ i,f i (x i)))
  simp_rw [hfg]
  have e:(∏ i,conj(f (Fin.revPerm i) (x (Fin.revPerm i))))=
      conj(∏ i,f i (x i)):=by
    rw [map_prod]
    exact Fintype.prod_equiv Fin.revPerm _ _ (fun _=>rfl)
  rw [e,map_mul]
  by_cases hx:Function.Injective x
  · rw [show W=(fun i=>starLabel (V (Fin.revPerm i))) from funext hv]
    rw [labels_point_reflection H E x hx V]
  · rw [profile_product_zero_noninj f hf x hx,map_zero,mul_zero,mul_zero]

#print axioms LinearJets.RadialGaussian.tupleFlip_volume
#print axioms LinearJets.RadialGaussian.reflected_tuple_value
end LinearJets.RadialGaussian

namespace LinearJets.RadialGaussian
theorem SLabels_cast_tuple {k n:ℕ} (e:k=n) (V:Fin n→Label) (f:Fin n→Test) :
    SLabels k (V∘Fin.cast e) (f∘Fin.cast e)=SLabels n V f := by
  subst n
  rfl

theorem reflected_word_value (H:CovariancePacketRelation) (E:CovarianceExchange)
    (o:Ops) (ho:o.star=starLabel)
    (l l':Wd) (hl:Ordered l) (hr:Reflected o l l') :
    val SLabels l'=conj(val SLabels l) := by
  have hn:l.length=l'.length:=by simpa using hr.length_eq
  let k:=l.length
  let V:Fin k→Label:=fun i=>(l.get i).1
  let f:Fin k→Test:=fun i=>(l.get i).2
  let W:Fin l'.length→Label:=fun i=>(l'.get i).1
  let g:Fin l'.length→Test:=fun i=>(l'.get i).2
  have e:∀ i:Fin k,
      W (Fin.cast hn i)=starLabel (V (Fin.revPerm i)) ∧
        ∀ x,g (Fin.cast hn i) (flip x)=conj(f (Fin.revPerm i) x):=by
    intro i
    have w:=hr.get (i:= (Fin.revPerm i).val) (Fin.revPerm i).isLt
      (by simpa [←hn] using (Fin.revPerm i).isLt)
    simpa [W,g,V,f,List.get_reverse',Fin.revPerm,ho] using w
  change SLabels l'.length W g=conj(SLabels k V f)
  rw [←SLabels_cast_tuple hn W g]
  exact reflected_tuple_value H E V _ f _ (Recon.WordSpaceForm.timeOrdered hl)
    (fun i=>(e i).1) (fun i=>(e i).2)

theorem reflected_null (H:CovariancePacketRelation) (E:CovarianceExchange)
    (V:Label) (hV:V∈null GLabels) :starLabel V∈null GLabels := by
  intro k i V' x hx
  let j:Fin k:=Fin.revPerm i
  let y:Fin k→E4:=flip∘x∘Fin.revPerm
  let W:Fin k→Label:=fun i=>starLabel (V' (Fin.revPerm i))
  have hy:Function.Injective y:=flipNativeIso.injective.comp (hx.comp Fin.revPerm.injective)
  have t:=labels_point_reflection H E y hy (Function.update W j V)
  have ex:(flip∘y∘Fin.revPerm)=x:=by funext i; simp [y,Function.comp_apply,flip_twice_native]
  have ew:(fun a=>starLabel (Function.update W j V (Fin.revPerm a)))=
      Function.update V' i (starLabel V):=by
    funext a
    by_cases ha:a=i
    · subst a; simp [j]
    · have h':Fin.revPerm a≠j:=fun q=>ha (Fin.revPerm.injective q)
      simp [Function.update_of_ne h',Function.update_of_ne ha,W,star_twice]
  rw [ex,ew,hV k j W y hy,map_zero] at t
  exact t

theorem reflected_star_star (V:Label) :starLabel (starLabel V)-V∈null GLabels := by
  rw [star_twice,sub_self]
  exact Submodule.zero_mem _

#print axioms LinearJets.RadialGaussian.reflected_word_value
#print axioms LinearJets.RadialGaussian.reflected_null
end LinearJets.RadialGaussian
