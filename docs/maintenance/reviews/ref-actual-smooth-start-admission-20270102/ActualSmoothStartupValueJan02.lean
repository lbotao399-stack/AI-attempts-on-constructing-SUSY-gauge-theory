import ActualSmoothScalarPreparedJan02
import YM.CF.Moto.Slate

/-! Direct finite top value extraction for the actual new scalar startup.
Candidate source imports are not yet elaborated. This file removes the
separate opaque hE/hK shape assumptions by using the actual finite Hub
and original forced registrar. No sorry or new axioms. -/
noncomputable section
namespace YM.CF.Py.Rate
open Matrix Complex Finset Function MeasureTheory RG Lattice Wilson
open SU Scree Pastry SplitFlag Skye WilsonStartup
open scoped Classical BigOperators Matrix.Norms.Frobenius ComplexConjugate

variable {n : Side}

/-- Exact number of actual Hub anchors over one fixed support. -/
lemma physicalHubCardJan02 (Q : Support (More n)) :
    ((univ : Finset (Hub n)).filter fun X => X.val.2=Q).card=Q.card := by
  classical
  apply Finset.card_bij (fun X _ => X.val.1)
  · intro X hX
    have he := (mem_filter.mp hX).2
    rw [←he]
    exact X.property
  · intro X hX Y hY h
    apply Subtype.ext
    exact Prod.ext h ((mem_filter.mp hX).2.trans (mem_filter.mp hY).2.symm)
  · intro x hx
    refine ⟨⟨(x,Q),hx⟩,?_ ,rfl⟩
    simp

lemma physicalHubShareJan02 (Q : Support (More n)) (hn : Q.Nonempty)
    (a : ℂ) :
    (∑ X : Hub n, if X.val.2=Q then a/(Q.card:ℂ) else 0)=a := by
  classical
  rw [←sum_filter]
  simp only [sum_const,physicalHubCardJan02,nsmul_eq_mul]
  have hc : (Q.card:ℂ)≠0 := by exact_mod_cast (card_pos.mpr hn).ne'
  field_simp

def smoothFaceExponentJan02 (p : BudgetPoint) (clip : Clip)
    (kfun : ℝ→ℝ) (κ β : ℝ) (U : Pane n) : ℂ :=
  ∑ f : Face (Per (More n)), if Healthy p.threshold (touched f) U then
     actualSmoothTopEJan02 kfun κ p.threshold clip.direct β (faceValue U f)
    else 0

def hollowLJan02 (n:Side) : ℂ →ₗ[ℂ] Cipher n :=
  (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (1:Cipher n)

lemma hollowLApplyJan02 (a:ℂ) :
    hollowLJan02 n a = hollow a := rfl

/-- The actual regular array at a real trial, before application of
the literal strict/closed mask conversion. -/
lemma smoothRealRegJan02 (p : BudgetPoint) (clip : Clip)
    (kfun : ℝ→ℝ) (κ β:ℝ) :
    (actualScalarTopStartJan02 (n:=n) p clip kfun κ β).1.1 =
      actualSmoothRegBudgetJan02 kfun κ p.threshold clip.direct β := by
  unfold actualScalarTopStartJan02 actualSmoothRegPairJan02
  simp only [star_ofReal]
  module

/-- All actual repeated support headings share the one face total,
not one full copy per anchor or a numerical support test. -/
lemma smoothExponentValueJan02 (p : BudgetPoint) (clip : Clip)
    (kfun : ℝ→ℝ) (κ β:ℝ) (U : Pane n) (hv:Rue.FleetS p.threshold U) :
    exponentL p (actualScalarTopStartJan02 p clip kfun κ β).1.1 U =
      hollow (smoothFaceExponentJan02 p clip kfun κ β U) := by
  classical
  rw [smoothRealRegJan02]
  let E(f:Face (Per (More n))) :=
     if Healthy p.threshold (touched f) U then
       actualSmoothTopEJan02 kfun κ p.threshold clip.direct β (faceValue U f)
     else 0
  have hX(X:Hub n) :
      numbE p.threshold X.val.2
        (actualSmoothRegBudgetJan02 kfun κ p.threshold clip.direct β X) U =
      ∑ f:Face (Per (More n)), if X.val.2=touched f then
           hollowLJan02 n (E f / ((touched f).card:ℂ))
         else 0 := by
    unfold numbE actualSmoothRegBudgetJan02
    by_cases h : Healthy p.threshold X.val.2 U
    · rw [Set.indicator_of_mem (show U∈{U | pingS p.threshold X.val.2 U} from
        (Rue.shoreK _ _ hv _).mpr h)]
      apply sum_congr rfl
      intro f _
      split_ifs with hf
      · unfold E
        rw [←hf,if_pos h,hollowLApplyJan02]
      · rfl
    · rw [Set.indicator_of_notMem (show U∉{U | pingS p.threshold X.val.2 U} from
        fun hh => h ((Rue.shoreK _ _ hv _).mp hh))]
      symm
      apply sum_eq_zero
      intro f _
      split_ifs with hf
      · unfold E
        rw [←hf,if_neg h,zero_div,map_zero]
      · rfl
  unfold exponentL smoothFaceExponentJan02
  simp_rw [hX,←map_ite,←map_sum]
  rw [←map_sum,sum_comm]
  apply congrArg (hollowLJan02 n)
  apply sum_congr rfl
  intro f _
  exact physicalHubShareJan02 (touched f)
    ⟨f.1,anchor_visit f⟩ (E f)

def smoothOwnerProductJan02 (p : BudgetPoint) (clip : Clip)
    (kfun : ℝ→ℝ) (κ β:ℝ) (U : Pane n) : ℝ :=
  ∏ D∈parts (widen p) (flags p.threshold U),
      smoothScalarMintJan02 clip p kfun κ β Complex.reCLM D U

lemma smoothFuelValueJan02 (p : BudgetPoint) (clip : Clip)
    (kfun : ℝ→ℝ) (κ β:ℝ) (v : Orbit n)
    (hv:Rue.FleetS p.threshold v.1) :
    fueled p (actualScalarTopStartJan02 p clip kfun κ β).1.2 v =
      hollow (smoothOwnerProductJan02 p clip kfun κ β v.1:ℂ) := by
  classical
  change fueled p (smoothScalarEntryJan02 clip p kfun κ β Complex.reCLM) v=_
  rw [smoothRegistryJan02 clip p kfun κ β Complex.reCLM v hv]
  have e (a:ℝ): moldV n a = algebraMap ℝ (Cipher n) a := by
    rw [Algebra.algebraMap_eq_smul_one]
    rfl
  simp_rw [e,←map_prod]
  rw [←e,Taxi.mon_v,smoothOwnerProductJan02]

/-- For the actual selected charged source it is enough to prove
the local raw support directly from the pointwise scalar equality:
no independent owner or repaired-operator comparison. -/
lemma smoothOwnerNonzeroFlagsJan02 (p : BudgetPoint) (clip : Clip)
    (kfun : ℝ→ℝ) (κ β u : ℝ) (r : ℝ) (U : Pane n) (z : ℂ)
    (he : Complex.exp z * (u:ℂ) =
      (∏ a : Face (Per (More n)),
         let g:=faceValue U a
         Real.exp (-(β-2*κ)*SU.group.price g) *
           (kfun (trace (SU.fund g)).re/kfun 2):ℝ))
    (hRoof : ∀ g:SU.E,kfun (trace (SU.fund g)).re≠0 →
      SU.group.chord g≤r) (hu:u≠0) :
    flags r U=∅ := by
  classical
  have hprod : (∏ a : Face (Per (More n)),
        let g:=faceValue U a
        Real.exp (-(β-2*κ)*SU.group.price g) *
         (kfun (trace (SU.fund g)).re/kfun 2):ℝ)≠0 := by
    intro h
    rw [h,Complex.ofReal_zero] at he
    exact (mul_ne_zero (Complex.exp_ne_zero _)
      (Complex.ofReal_ne_zero.mpr hu)) he
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨a,ha,hb⟩ := (flags_spec ..).mp hx
  have hc := (Finset.prod_ne_zero_iff.mp hprod) a (mem_univ _)
  have hk : kfun (trace (SU.fund (faceValue U a))).re≠0 :=
    (div_ne_zero_iff.mp (right_ne_zero_of_mul hc)).1
  exact hb.not_ge (hRoof _ hk)

/-- Once the direct original signed scalar split is proved, the
actual physical value theorem needs no separate E/K read or raw
restoration assumptions. -/
theorem smoothPhysicalTopValueJan02
    {K : Teller SU.group} {R : Patch} {L : ChartRatio SU.group}
    {V : Vale.Grace K R L} {d:ℝ} {m N B:Side}
    {U : Grasp V.U B d} {W : GivenX V U} {J : Robes N V W}
    (p : BudgetPoint) (κ β:ℝ) (kfun:ℝ→ℝ)
    (S:Loom (mid m B)) (v:Orbit (mid m B))
    (roof:Roof _ J.k J.roomX J.n S)
    (hRound:U.roundZ≤(mid m B).val)
    (hv:Rue.FleetS p.threshold v.1)
    (hRoof: ∀ g:SU.E,kfun (trace (SU.fund g)).re≠0 →
      SU.group.chord g≤J.k)
    (hSplit: Complex.exp (-(↑((V.L.path 0).inChannels K.top.clip p β v.1):ℂ)+
         smoothFaceExponentJan02 p K.top.clip kfun κ β v.1) *
       (smoothOwnerProductJan02 p K.top.clip kfun κ β v.1:ℂ)=
       (∏ a:Face (Per (More (mid m B))),
          let g:=faceValue v.1 a
          Real.exp (-(β-2*κ)*SU.group.price g) *
            (kfun (trace (SU.fund g)).re/kfun 2):ℝ)) :
    denZ (construct p (V.L.path 0) K.top.clip (vanilla _) β
       (actualScalarTopStartJan02 p K.top.clip kfun κ β).1 0) U S v =
       actualSmoothBareRawJan02 (U:=U) kfun κ β v := by
  exact scalarPhysicalDenZJan02 p κ β kfun S v roof hRound
    (smoothOwnerProductJan02 p K.top.clip kfun κ β v.1)
    (smoothFaceExponentJan02 p K.top.clip kfun κ β v.1)
    (smoothExponentValueJan02 p K.top.clip kfun κ β v.1 hv)
    (smoothFuelValueJan02 p K.top.clip kfun κ β v hv)
    hSplit (smoothOwnerNonzeroFlagsJan02 p K.top.clip kfun κ β _ J.k v.1 _
      hSplit hRoof)
end YM.CF.Py.Rate
