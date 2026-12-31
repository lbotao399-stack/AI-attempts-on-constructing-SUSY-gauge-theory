# Native weight7 odd invariant raw span via existing exact MassLift.ColorSum

Companion B1 actual 24 low-label basis and symmetric A7, U10 no-odd gluing. Native exact donor n1/research/mass_gap_d01_residual_plus_transfer_20261230/ColorSum.lean, Cycle.lean, Averaging.lean already proves actual color twelve projection, generic-letter equal_color, advance and four_singleton. New source candidate below generalizes only two-letter singlet formula to Fλ; no numerical color algebra or coefficient extraction. Raw odd weight≤7 span allows all (ρ,σ) and both raw orders; actual Classical quotient antisym and scalar commuting reduce to 24 sym classes. B1 requested full native-source construction while handling independent Smooth test and depth indexing. No replay.

~~~lean
import MassLift.ColorSum
import LatticeDag.Symmetry
noncomputable section
open scoped BigOperators
open LatticeGap LatticeDag.Symmetry
namespace MassLift

def anySinglet (x y : Letter) : Raw :=
  ∑ c : Fin 3, word [(x,c),(y,c)]

theorem twelve_any_diagonal (x y : Letter) (a : Fin 3) :
    twelve (word [(x,a),(y,a)]) = (4:ℂ) • anySinglet x y := by
  rw [twelve_apply,equal_color,if_pos rfl]
  let f := fun c : Fin 3 => FreeAlgebra.ι ℂ (x,c) * FreeAlgebra.ι ℂ (y,c)
  have e : f a + f (a+1) + f (a+1+1) = ∑ c,f c := by
    calc
      _ = ∑ c : Fin 3,f (a+c) := by
        rw [Fin.sum_univ_three,add_zero,add_assoc a,one_add_one_eq_two]
      _ = _ := Equiv.sum_comp (Equiv.addLeft a) f
  simp only [map_smul,anySinglet,word,List.map_cons,List.map_nil,
    List.prod_cons,List.prod_nil,mul_one,map_mul,advance,←smul_add]
  exact congrArg ((4:ℂ) • ·) e

theorem twelve_any_off (x y : Letter) {a b : Fin 3} (h : a ≠ b) :
    twelve (word [(x,a),(y,b)]) = 0 := by
  rw [twelve_apply,equal_color,if_neg h,map_zero,map_zero,add_zero,add_zero]

abbrev MixedShape := Fin 4 × Fin 4 × Fin 4 × Bool

def oddPairRaw (j : MixedShape) : Raw :=
  if j.2.2.2 then anySinglet (.curv [] j.1 j.2.1) (.gluino [] j.2.2.1)
  else anySinglet (.gluino [] j.2.2.1) (.curv [] j.1 j.2.1)

def oddRawPairs : Submodule ℂ Raw := Submodule.span ℂ (Set.range oddPairRaw)

theorem twelve_mixed_mem (x y : Letter) (a b : Fin 3)
    (h : anySinglet x y ∈ oddRawPairs) : twelve (word [(x,a),(y,b)]) ∈ oddRawPairs := by
  by_cases h' : a=b
  · rw [h',twelve_any_diagonal]
    exact Submodule.smul_mem _ _ h
  · rw [twelve_any_off _ _ h']
    exact zero_mem _

def oddTwelve : Raw →ₗ[ℂ] Raw :=
  twelve.comp (LinearMap.id - par.toLinearMap)

theorem oddTwelve_apply (P : Raw) : oddTwelve P = twelve (P-par P) := rfl

theorem oddTwelve_of_twelve_mem (w : List Factor)
    (h : twelve (word w)∈oddRawPairs) : oddTwelve (word w)∈oddRawPairs := by
  rw [oddTwelve_apply,map_sub,par_word,map_smul]
  exact sub_mem h (Submodule.smul_mem _ _ h)

theorem curvSpin_mem (ρ σ α : Fin 4) :
    anySinglet (.curv [] ρ σ) (.gluino [] α) ∈ oddRawPairs :=
  Submodule.subset_span ⟨⟨ρ,σ,α,true⟩,by simp [oddPairRaw]⟩

theorem spinCurv_mem (ρ σ α : Fin 4) :
    anySinglet (.gluino [] α) (.curv [] ρ σ) ∈ oddRawPairs :=
  Submodule.subset_span ⟨⟨ρ,σ,α,false⟩,by simp [oddPairRaw]⟩

theorem oddTwelve_raw7 {P : Raw} (hp : P∈rawDim 7) :
    oddTwelve P ∈ oddRawPairs := by
  induction hp using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ hi hj => rw [map_add]; exact add_mem hi hj
  | smul _ _ _ hi => rw [map_smul]; exact Submodule.smul_mem _ _ hi
  | mem P hp =>
    obtain ⟨w,hw,hn,rfl⟩ := hp
    match w,hw,hn with
    | [(x,a)], _, _ =>
      apply oddTwelve_of_twelve_mem
      simp [twelve_apply,four_singleton]
    | (x,a)::(y,b)::l, _, hn =>
      have hx := x.three_le
      have hy := y.three_le
      simp only [wordWeight,List.map_cons,List.sum_cons] at hn
      have he : l=[] := by
        cases l with
        | nil => rfl
        | cons p l =>
          have hp0 := p.1.three_le
          simp only [wordWeight,List.map_cons,List.sum_cons] at hn
          omega
      rw [he]
      cases x with
      | curv ds ρ σ =>
        cases y with
        | curv es τ υ =>
          simp only [Letter.weight] at hn
          omega
        | gluino es α =>
          have hd : ds=[] := List.length_eq_zero_iff.mp (by simp only [Letter.weight] at hn; omega)
          have hE : es=[] := List.length_eq_zero_iff.mp (by simp only [Letter.weight] at hn; omega)
          subst ds;subst es
          apply oddTwelve_of_twelve_mem
          exact twelve_mixed_mem _ _ a b (curvSpin_mem ρ σ α)
      | gluino ds α =>
        cases y with
        | gluino es β =>
          rw [oddTwelve_apply,par_word]
          simp [Exchange.isGluino]
        | curv es ρ σ =>
          have hd : ds=[] := List.length_eq_zero_iff.mp (by simp only [Letter.weight] at hn; omega)
          have hE : es=[] := List.length_eq_zero_iff.mp (by simp only [Letter.weight] at hn; omega)
          subst ds;subst es
          apply oddTwelve_of_twelve_mem
          exact twelve_mixed_mem _ _ a b (spinCurv_mem ρ σ α)

theorem odd_part_in_pairs {P : Raw} (hp : P∈polyDim 7) :
    P-par P ∈ oddRawPairs := by
  have h := oddTwelve_raw7 hp.1
  rw [oddTwelve_apply,twelve_invariant (sub_mem hp (par_dim hp))] at h
  simpa only [inv_smul_smul₀ (by norm_num : (12:ℂ) ≠ 0)] using
    Submodule.smul_mem oddRawPairs (12:ℂ)⁻¹ h

theorem odd_in_pairs {P : Raw} (hp : P∈polyDim 7) (hpar : par P = -P) :
    P∈oddRawPairs := by
  have h := odd_part_in_pairs hp
  rw [hpar,sub_neg_eq_add,←two_smul ℂ] at h
  simpa only [inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)] using
    Submodule.smul_mem oddRawPairs (2:ℂ)⁻¹ h

end MassLift
end
#print axioms MassLift.twelve_any_diagonal
#print axioms MassLift.oddTwelve_raw7
#print axioms MassLift.odd_part_in_pairs
#print axioms MassLift.odd_in_pairs
~~~

Exact source candidate unreplayed. The Mathlib tactics should be close to existing MassLift.ColorSum.twelve_pairs. In branch h proofs, hn after outer simp may contain wordWeight l unfolded as List.map sum; once cases l, repeat simp only [wordWeight,List.map_cons,List.sum_cons] as in donor; types Letter.weight simplify. If rw [he] leaves unwanted hn l variable, subst l instead. Source scopes: native LatticeDag.Symmetry.par_word keeps actual parity; anySinglet raw includes both orientations unsymmetrized because this is span before quotient, not final covariant A7. For the gluino-gluino branch simp [Exchange.isGluino] closes sign +, then zero_mem. No generic matrix fit or source assumptions. No full physical history or score.
## Exact quotient span in sorted 24 coordinates (source candidate)

Continue using actual native B7 dictionary import LatticeGap.FilledWeightSevenHalvesDictionary for CurrentIndex/currentRaw. No actual numerical Z needed. This quotient step reduces all raw odd pairs to the 24 class representatives; B1's unit radial Smooth tests separately give independence.
~~~lean
import LatticeGap.FilledWeightSevenHalvesDictionary
-- plus exact prior module with source above
namespace MassLift
open scoped BigOperators
open LatticeGap LatticeDag.Symmetry FilledWeightSevenHalves
noncomputable section

theorem curvature_swap_actual (Φ : Smooth) (ρ σ : Fin 4) (x : R4) :
    Φ.curvature ρ σ x = -Φ.curvature σ ρ x := by
  funext c
  fin_cases c <;> simp [Smooth.curvature,LatticeGap.cross] <;> ring

theorem curvature_diag_actual (Φ : Smooth) (ρ : Fin 4) (x : R4) :
    Φ.curvature ρ ρ x = 0 := by
  funext c
  fin_cases c <;> simp [Smooth.curvature,LatticeGap.cross]

theorem class_eq_of_value_eq {P Q : Raw}
    (h : ∀ Φ : Smooth,Φ.value P = Φ.value Q) :
    classicalZero.mkQ P = classicalZero.mkQ Q := by
  apply sub_eq_zero.mp
  rw [←map_sub,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,mem_zero]
  intro Φ
  rw [map_sub,h Φ,sub_self]

theorem mixed_reverse_class (ρ σ α : Fin 4) :
    classicalZero.mkQ (anySinglet (.gluino [] α) (.curv [] ρ σ)) =
      classicalZero.mkQ (anySinglet (.curv [] ρ σ) (.gluino [] α)) := by
  apply class_eq_of_value_eq
  intro Φ
  simp only [anySinglet,map_sum,word,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,map_mul,Smooth.value,FreeAlgebra.lift_ι_apply,
    Smooth.factor,Smooth.covs,List.foldr_nil]
  apply Finset.sum_congr rfl
  intro c _
  exact (Algebra.commutes _ _).eq.symm

theorem mixed_swap_class (ρ σ α : Fin 4) :
    classicalZero.mkQ (anySinglet (.curv [] ρ σ) (.gluino [] α)) =
    -classicalZero.mkQ (anySinglet (.curv [] σ ρ) (.gluino [] α)) := by
  rw [←map_neg]
  apply class_eq_of_value_eq
  intro Φ
  simp only [anySinglet,map_neg,map_sum,word,List.map_cons,List.map_nil,
    List.prod_cons,List.prod_nil,mul_one,map_mul,Smooth.value,FreeAlgebra.lift_ι_apply,
    Smooth.factor,Smooth.covs,List.foldr_nil,Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro c _
  have h := congrFun (curvature_swap_actual Φ ρ σ 0) c
  change Φ.curvature ρ σ 0 c = -Φ.curvature σ ρ 0 c at h
  rw [h,map_neg,neg_mul]

theorem mixed_diag_class (ρ α : Fin 4) :
    classicalZero.mkQ (anySinglet (.curv [] ρ ρ) (.gluino [] α)) = 0 := by
  rw [←map_zero classicalZero.mkQ]
  apply class_eq_of_value_eq
  intro Φ
  simp only [anySinglet,map_sum,word,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,map_mul,Smooth.value,FreeAlgebra.lift_ι_apply,
    Smooth.factor,Smooth.covs,List.foldr_nil,curvature_diag_actual,Pi.zero_apply,
    map_zero,zero_mul,Finset.sum_const_zero]

def sortedMixedClass (q : CurrentIndex) : Classical :=
  classicalZero.mkQ (currentRaw q)
def sortedMixedSpan : Submodule ℂ Classical :=
  Submodule.span ℂ (Set.range sortedMixedClass)

theorem curvSpin_class_mem (ρ σ α : Fin 4) :
    classicalZero.mkQ (anySinglet (.curv [] ρ σ) (.gluino [] α)) ∈ sortedMixedSpan := by
  rcases lt_trichotomy ρ σ with h|h|h
  · exact Submodule.subset_span ⟨(⟨(ρ,σ),h⟩,α),rfl⟩
  · subst σ
    rw [mixed_diag_class]
    exact zero_mem _
  · rw [mixed_swap_class]
    exact neg_mem (Submodule.subset_span ⟨(⟨(σ,ρ),h⟩,α),rfl⟩)

theorem oddPair_class_mem (j : MixedShape) :
    classicalZero.mkQ (oddPairRaw j) ∈ sortedMixedSpan := by
  obtain ⟨ρ,σ,α,b⟩ := j
  cases b
  · rw [oddPairRaw,if_neg (by decide),mixed_reverse_class]
    exact curvSpin_class_mem ρ σ α
  · rw [oddPairRaw,if_pos rfl]
    exact curvSpin_class_mem ρ σ α

theorem oddRawPairs_class_mem {P : Raw} (h : P∈oddRawPairs) :
    classicalZero.mkQ P ∈ sortedMixedSpan := by
  unfold oddRawPairs at h
  induction h using Submodule.span_induction with
  | zero => simpa only [map_zero] using (zero_mem sortedMixedSpan)
  | add _ _ _ _ hi hj => rw [map_add]; exact add_mem hi hj
  | smul _ _ _ hi => rw [map_smul]; exact Submodule.smul_mem _ _ hi
  | mem _ hx =>
    obtain ⟨j,rfl⟩ := hx
    exact oddPair_class_mem j

theorem oddLabel7_in_sorted_span {V : Label}
    (hd : V∈Label.dim 7) (hodd : lpar V = -V) :
    V.val∈sortedMixedSpan := by
  obtain ⟨P,hP,e⟩ := hd
  have hR : classicalZero.mkQ (P-par P) ∈ sortedMixedSpan :=
    oddRawPairs_class_mem (odd_part_in_pairs hP)
  have he := lpar_mk V P e.symm
  rw [hodd] at he
  change -V.val = classicalZero.mkQ (par P) at he
  rw [map_sub,e,←he,sub_neg_eq_add,←two_smul ℂ] at hR
  simpa only [inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)] using
    Submodule.smul_mem sortedMixedSpan (2:ℂ)⁻¹ hR

end
end MassLift
#print axioms MassLift.mixed_reverse_class
#print axioms MassLift.mixed_swap_class
#print axioms MassLift.oddLabel7_in_sorted_span
~~~
Uncompiled. API tips: if curvature functions are vector Pi, simp pointwise after funext/fin_cases and unfold Pi operations; ring only scalar complex. Algebra.commutes needs explicit scalar and spin operator arguments if inference chooses wrong direction. In mixed_swap, use direct equality per sum orientation and map_neg explicitly; exact Finset.sum_neg_distrib direction might need rw ← instead of simp. In oddPair_class_mem, Bool coercion after cases b may require simp rather than rw with rfl. For sorted class membership rfl expected because anySinglet definition same pairRaw list as B7 currentRaw. For one chosen label class V.val representation e orientation matches native LatticeDag.Flow.evenDim. If obtain ⟨P,hP,e⟩ := hd fails unfold Label.dim/labelsUpTo or use same pattern from exact native evenDim. This supplies full mathematical span with executable-oriented native source, not independence or native pass. B1 has constant Smooth proof separately. No score.
## Actual 24-coordinate linear surjectivity into odd Label block (source only)

Use just-proved sortedMixedSpan and B7 current_mem. This registers exact low coordinate map, not arbitrary chosen finite rank. B1's explicit unit Smooth test will supply injectivity on same class; below no independent assumptions except subsequent actual test equality.
~~~lean
namespace MassLift
open scoped BigOperators
open LatticeGap LatticeDag.Symmetry FilledWeightSevenHalves
noncomputable section

def OddSeven : Submodule ℂ Label := Label.dim 7 ⊓ LinearMap.ker (lpar+LinearMap.id)

def currentLabel (q : CurrentIndex) : Label :=
  ⟨classicalZero.mkQ (currentRaw q),
    labelsUpTo_le 7 (Submodule.mem_map_of_mem (current_mem q))⟩

theorem currentLabel_dim (q : CurrentIndex) : currentLabel q∈Label.dim 7 :=
  Submodule.mem_map_of_mem (current_mem q)

theorem currentRaw_odd (q : CurrentIndex) : par (currentRaw q)=-currentRaw q := by
  simp [currentRaw,pairRaw,map_sum,par_word,Exchange.isGluino,Finset.sum_neg_distrib]

theorem currentLabel_odd (q : CurrentIndex) : lpar (currentLabel q)=-currentLabel q := by
  apply Subtype.ext
  rw [lpar_mk _ _ rfl,currentRaw_odd,map_neg]
  rfl

def currentOdd (q : CurrentIndex) : OddSeven :=
  ⟨currentLabel q,⟨currentLabel_dim q,by
    rw [LinearMap.mem_ker,LinearMap.add_apply,LinearMap.id_apply,currentLabel_odd,neg_add_cancel]⟩⟩

def currentColumn : (CurrentIndex→ℂ) →ₗ[ℂ] OddSeven where
  toFun z := ∑ q,z q • currentOdd q
  map_add' z w := by simp [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' a z := by simp [Pi.smul_apply,smul_smul,Finset.smul_sum]

def classColumn : (CurrentIndex→ℂ) →ₗ[ℂ] Classical where
  toFun z := ∑ q,z q • sortedMixedClass q
  map_add' z w := by simp [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' a z := by simp [Pi.smul_apply,smul_smul,Finset.smul_sum]

theorem classColumn_current (z : CurrentIndex→ℂ) : (currentColumn z).val.val = classColumn z := by
  rw [currentColumn,LinearMap.coe_mk,AddHom.coe_mk,classColumn,LinearMap.coe_mk,AddHom.coe_mk]
  simp [currentOdd,currentLabel,sortedMixedClass]

theorem sorted_le_classColumn : sortedMixedSpan ≤ LinearMap.range classColumn := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨q,rfl⟩
  refine ⟨Pi.single q 1,?_⟩
  change (∑ j,(Pi.single q 1 : CurrentIndex→ℂ) j • sortedMixedClass j)=sortedMixedClass q
  rw [Finset.sum_eq_single q]
  · simp
  · intro j _ h; simp [Pi.single_apply,h]
  · simp

theorem currentColumn_surjective : Function.Surjective currentColumn := by
  intro V
  have hodd : lpar V.val = -V.val := by
    have h := V.property.2
    rw [LinearMap.mem_ker,LinearMap.add_apply,LinearMap.id_apply] at h
    exact eq_neg_iff_add_eq_zero.mpr h
  have hs := sorted_le_classColumn (oddLabel7_in_sorted_span V.property.1 hodd)
  obtain ⟨z,hz⟩:= hs
  refine ⟨z,?_⟩
  apply Subtype.ext
  apply Subtype.ext
  exact (classColumn_current z).trans hz

-- Concrete unit radial tests from B1 source give actual hread;
-- never pick arbitrary linear functionals as rank witness.
theorem currentColumn_injective
    (Φ : CurrentIndex → Smooth) (v : ∀ q,Smooth.Grassmann (Φ q).size)
    (hv : ∀ q,v q≠0)
    (hread : ∀ q r,(Φ q).eval (sortedMixedClass r) = if r=q then v q else 0) :
    Function.Injective currentColumn := by
  intro z w h
  have hc : classColumn z=classColumn w := by
    rw [←classColumn_current,←classColumn_current,h]
  funext q
  have he := congrArg ((Φ q).eval) hc
  have ev (u : CurrentIndex→ℂ) : (Φ q).eval (classColumn u)=u q • v q := by
    change (Φ q).eval (∑ j,u j • sortedMixedClass j)=_
    rw [map_sum]
    simp only [map_smul,hread]
    rw [Finset.sum_eq_single q]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  rw [ev,ev] at he
  have hz : (z q-w q) • v q=0 := by rw [sub_smul,he,sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right (hv q))

def actualCurrentEquiv
    (Φ : CurrentIndex → Smooth) (v : ∀ q,Smooth.Grassmann (Φ q).size)
    (hv : ∀ q,v q≠0)
    (hread : ∀ q r,(Φ q).eval (sortedMixedClass r) = if r=q then v q else 0) :
    (CurrentIndex→ℂ) ≃ₗ[ℂ] OddSeven :=
  LinearEquiv.ofBijective currentColumn
    ⟨currentColumn_injective Φ v hv hread,currentColumn_surjective⟩
end
end MassLift
~~~
Uncompiled. Exact native labelsUpTo_le appears in prior MassLift.DegreeThree.labelOf; if name scope requires open LatticeDag use that. For classColumn_current use composition of two Submodule.subtype linear maps rather than rewrite implementation names if elaboration doesn't simplify, then prove equality per currentOdd term. The hread is explicit actual supplied unit Smooth test constructor on this exact currentRaw class; B1's test Φ_q yields v_q=ι(1) with one color and spin. Mathematical surjectivity exact via finite range and Pi.single, no choice of arbitrary basis. Thus actualCurrentEquiv supplies B1's numerical map through inverse of exact finite 24 physical class basis, not independently fitted abstract equivalence. No score/native pass.

Preferred exact classColumn_current proof replacing implementation-coercion rw (all actual carriers linear):
~~~lean
theorem classColumn_current (z : CurrentIndex→ℂ) : (currentColumn z).val.val = classColumn z := by
  change labels.subtype (OddSeven.subtype (∑ q,z q • currentOdd q)) =
    ∑ q,z q • sortedMixedClass q
  simp only [map_sum,map_smul]
  rfl
~~~
This uses two native submodule inclusions and exact currentOdd definition, not any arbitrary projection. B1 physical Smooth tests still needed for injection. No replay.