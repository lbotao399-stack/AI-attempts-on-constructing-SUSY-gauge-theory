import TargetReconstruction.Cone.VarFlux

namespace TargetReconstruction.Cone
open Matrix Complex MeasureTheory Filter Paper Function
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
noncomputable section
namespace Variation
open Words
open Flux (hit)
variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
    {k : ℕ} {x : Fin k → Space} {u : Fin k → V} {i j : Fin k}
variable {d : Fin 4 → Module.End ℂ V} {D : Module.End ℂ V} {J : Fin 4 → V}

open Flux.Bump (weight)
variable {f : Space → ℝ} {μ ν : Fin 4}

def slide (x : Fin k → Space) (i : Fin k) (ν : Fin 4) (t : ℝ) := update x i (x i + t • axis ν)

@[simp] theorem slide_zero (x : Fin k → Space) (i : Fin k) (ν : Fin 4) : slide x i ν 0 = x := by
  simp [slide]

theorem slideCont (x : Fin k → Space) (i : Fin k) (ν : Fin 4) : Continuous (slide x i ν) :=
  continuous_const.update i (by fun_prop)

theorem slideInj (hx : Injective x) (i : Fin k) (ν : Fin 4) :
    ∀ᶠ t in 𝓝 0, Injective (slide x i ν t) :=
  (slideCont x i ν).continuousAt.eventually (openInj (by simpa using hx))

theorem derivAt (hd : Derives G d) (i : Fin k) (ν : Fin 4) (v : V) (u : Fin k → V)
    {t : ℝ} (ht : Injective (slide x i ν t)) :
    HasDerivAt (fun s => G k (slide x i ν s) (update u i v))
      (G k (slide x i ν t) (update u i (d ν v))) t := by
  have h := hd ν v k i u _ ht
  rw [← sub_self t] at h
  refine (h.comp_sub_const t t).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  simp [slide,add_assoc,← add_smul]

/-- A continuous derivative on a compact set can be integrated there. -/
theorem underIntegral {F H : ℝ → Space → ℂ} {K : Set Space} (hK : IsCompact K)
    {s : Set ℝ} (hs : IsCompact s) (hn : s ∈ 𝓝 (0:ℝ))
    (hc : ContinuousOn (fun p : ℝ × Space => F p.1 p.2) (s ×ˢ K))
    (hd : ContinuousOn (fun p : ℝ × Space => H p.1 p.2) (s ×ˢ K))
    (h : ∀ t ∈ s, ∀ p ∈ K, HasDerivAt (fun t => F t p) (H t p) t) :
    HasDerivAt (fun t => ∫ p in K, F t p) (∫ p in K, H 0 p) 0 := by
  obtain ⟨C,hC⟩ := (hs.prod hK).exists_bound_of_continuousOn hd
  have hF (t : ℝ) (ht : t ∈ s) : ContinuousOn (F t) K :=
    hc.comp (continuous_const.prodMk continuous_id).continuousOn fun p hp => ⟨ht,hp⟩
  have hH : ContinuousOn (H 0) K :=
    hd.comp (continuous_const.prodMk continuous_id).continuousOn fun p hp => ⟨mem_of_mem_nhds hn,hp⟩
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := H)
    (μ := volume.restrict K) (bound := fun _ => C) hn ?_
    ((hF _ (mem_of_mem_nhds hn)).integrableOn_compact hK)
    (hH.aestronglyMeasurable hK.measurableSet) ?_ ?_ ?_).2
  · filter_upwards [hn] with t ht
    exact (hF t ht).aestronglyMeasurable hK.measurableSet
  · filter_upwards [ae_restrict_mem hK.measurableSet] with p hp t ht
    exact hC (t,p) ⟨ht,hp⟩
  · exact continuousOn_const.integrableOn_compact hK
  · filter_upwards [ae_restrict_mem hK.measurableSet] with p hp t ht
    exact h t ht p hp

def term (G : Points V) (a : V) (g : Space → ℝ) (x : Fin k → Space) (u : Fin k → V) (p : Space) :=
  (g p : ℂ) * G (k+1) (Fin.cons p x) (Fin.cons a u)

theorem termCont (E : RightAngles o G) (a : V) {g : Space → ℝ} (hg : Continuous g)
    (i : Fin k) (ν : Fin 4) (u : Fin k → V) {s : Set ℝ}
    (h : ∀ t ∈ s, ∀ p ∈ tsupport g, Injective (Fin.cons p (slide x i ν t))) :
    ContinuousOn (fun p : ℝ × Space => term G a g (slide x i ν p.1) u p.2) (s ×ˢ tsupport g) := by
  have c : Continuous (fun p : ℝ × Space => (Fin.cons p.2 (slide x i ν p.1) : Fin (k+1) → Space)) := by
    refine continuous_pi fun j => ?_
    cases j using Fin.cases with
    | zero => simp only [Fin.cons_zero]; exact continuous_snd
    | succ j =>
      simp only [Fin.cons_succ]
      exact (continuous_apply j).comp ((slideCont x i ν).comp continuous_fst)
  intro p hp
  exact (((continuous_ofReal.comp (hg.comp continuous_snd)).continuousAt).mul
    ((cont E (h _ hp.1 _ hp.2) (Fin.cons a u)).comp
      (f := fun p : ℝ × Space => (Fin.cons p.2 (slide x i ν p.1) : Fin (k+1) → Space)) (x := p) c.continuousAt)).continuousWithinAt

theorem termDeriv (E : RightAngles o G) (hd : Derives G d) (a : V) {g : Space → ℝ}
    (hg : Continuous g) (hk : HasCompactSupport g) (i : Fin k) (ν : Fin 4) (u : Fin k → V) (v : V)
    {s : Set ℝ} (hs : IsCompact s) (hn : s ∈ 𝓝 (0:ℝ))
    (h : ∀ t ∈ s, ∀ p ∈ tsupport g, Injective (Fin.cons p (slide x i ν t))) :
    HasDerivAt (fun t => ∫ p, term G a g (slide x i ν t) (update u i v) p)
      (∫ p, term G a g x (update u i (d ν v)) p) 0 := by
  have e (y : Fin k → Space) (w : Fin k → V) :
      (∫ p in tsupport g, term G a g y w p) = ∫ p, term G a g y w p := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => ?_
    simp [term,image_eq_zero_of_notMem_tsupport hp]
  have ha : HasDerivAt (fun t => ∫ p in tsupport g, term G a g (slide x i ν t) (update u i v) p)
      (∫ p in tsupport g, term G a g (slide x i ν 0) (update u i (d ν v)) p) 0 := by
    refine underIntegral (F := fun t => term G a g (slide x i ν t) (update u i v))
      (H := fun t => term G a g (slide x i ν t) (update u i (d ν v)))
      hk.isCompact hs hn (termCont E _ hg i ν _ h) (termCont E _ hg i ν _ h) ?_
    intro t ht p hp
    have eq (r : ℝ) : Fin.cons p (slide x i ν r) = slide (Fin.cons p x) i.succ ν r := by
      simp only [slide, Fin.cons_update,Fin.cons_succ]
    have hi := h t ht p hp
    rw [eq] at hi
    simp only [term,eq,Fin.cons_update]
    exact (derivAt hd i.succ ν v (Fin.cons a u) hi).const_mul _
  simpa only [e,slide_zero] using ha

theorem comm (E : RightAngles o G) (hd : Derives G d) (B : Flux.Bump o G J D) (ν : Fin 4) (v : V) :
    Same G (D (d ν v)) (d ν (D v)) := by
  apply same_iff.mpr
  intro k i u x hx
  obtain ⟨f,hf,hs,h₁,h₀⟩ := cutoff hx i
  have hmove : ∀ᶠ t in 𝓝 (0:ℝ), Injective (slide x i ν t) ∧
      (∀ᶠ p in 𝓝 (slide x i ν t i), f p = 1) ∧
      ∀ j, j ≠ i → ∀ᶠ p in 𝓝 (slide x i ν t j), f p = 0 := by
    have hm : Tendsto (fun t : ℝ => x i + t • axis ν) (𝓝 0) (𝓝 (x i)) := by
      simpa using (show Continuous (fun t : ℝ => x i + t • axis ν) by fun_prop).continuousAt (x := 0) |>.tendsto
    filter_upwards [slideInj hx i ν, hm.eventually h₁.eventually_nhds] with t hi ht
    refine ⟨hi, by simpa [slide] using ht, fun j hj => ?_⟩
    simpa [slide,hj] using h₀ j hj
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp hmove
  let s := Metric.closedBall (0:ℝ) (r/2)
  have hsub : s ⊆ Metric.ball (0:ℝ) r := Metric.closedBall_subset_ball (half_lt_self hr)
  let A (v : V) (t : ℝ) := -(∑ μ, weight μ * ∫ p, term G (J μ) (fun q => fderiv ℝ f q (axis μ))
    (slide x i ν t) (update (pre o i u) i v) p)
  have ha (v : V) : (fun t => G k (slide x i ν t) (update u i (D v))) =ᶠ[𝓝 0] A v := by
    filter_upwards [hmove] with t ht
    exact (bumpAt B ht.1 u v hf hs ht.2.1 ht.2.2).symm
  have hD : HasDerivAt (A v) (G k x (update u i (D (d ν v)))) 0 := by
    rw [← bumpAt B hx u (d ν v) hf hs h₁ h₀]
    unfold A
    apply HasDerivAt.fun_neg
    apply HasDerivAt.fun_sum
    intro μ _
    apply HasDerivAt.const_mul
    have hc : ContDiff ℝ ∞ (fun q => fderiv ℝ f q (axis μ)) :=
      (hf.fderiv_right (by simp)).clm_apply contDiff_const
    refine termDeriv E hd _ (g := fun q => fderiv ℝ f q (axis μ))
      hc.continuous
      (hs.fderiv_apply ℝ _) i ν _ _ (isCompact_closedBall _ _) (Metric.closedBall_mem_nhds _ (half_pos hr)) ?_
    intro t ht p hp
    obtain ⟨hi,h₁',h₀'⟩ := h (hsub ht)
    exact Fin.cons_injective_iff.mpr ⟨outside h₁' h₀' μ hp,hi⟩
  exact (hD.congr_of_eventuallyEq (ha v)).unique (hd ν (D v) k i u x hx)

theorem dPar (E : RightAngles o G) (hd : Derives G d) (μ : Fin 4) (v : V) :
    Same G (o.par (d μ v)) (d μ (o.par v)) := by
  apply same_iff.mpr
  intro k i u x hx
  have e : o.par ∘ (o.par ∘ u) = u := by ext; simp [twice]
  have h := hd μ v k i (o.par ∘ u) x hx
  rw [← parG E hx (update (o.par ∘ u) i (d μ v)), parUpdate,e] at h
  refine (hd μ (o.par v) k i u x hx).unique ?_ |>.symm
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [slideInj hx i μ] with t ht
  unfold slide at ht
  rw [← parG E ht (update (o.par ∘ u) i v),parUpdate,e]

def orient (μ : Fin 4) : ℝ := if μ = 3 then -1 else 1

theorem mirrorSlide (x : Fin k → Space) (i : Fin k) (μ : Fin 4) (t : ℝ) :
    mirror flip (slide x i μ t) = slide (mirror flip x) i.rev μ (orient μ * t) := by
  rw [slide,mirUpdate,slide]
  have e : mirror flip x i.rev = flip (x i) := by simp [mirror]
  rw [e]
  congr 1
  ext n
  by_cases g : n = μ
  · subst n
    by_cases h : μ = 3 <;> simp [flip_coord,axis,orient,h]
    ring
  · simp [flip_coord,axis,g]

theorem mirrorTwice (x : Fin k → Space) : mirror flip (mirror flip x) = x := by
  funext n; simp [mirror]

theorem removeStars (E : RightAngles o G) (hx : Injective x) (u : Fin k → V) (i : Fin k) (v : V) :
    G k x (update (mirror o.star (mirror o.star u)) i v) = G k x (update u i v) := by
  apply eqG hx
  intro n
  by_cases h : n = i
  · rw [h,update_self,update_self]
    exact Same.refl _
  simp only [update_of_ne h,mirror,Fin.rev_rev]
  exact E.star_star _

/-- Differentiation commutes with reflection, with the opposite sign for time. -/
theorem dStar (E : RightAngles o G) (hd : Derives G d) (μ : Fin 4) (v : V) :
    Same G (o.star (d μ v)) ((orient μ : ℂ) • d μ (o.star v)) := by
  apply same_iff.mpr
  intro k i u x hx
  let z := mirror flip x
  let w := mirror o.star u
  have hz : Injective z := flipInj hx
  have eq (y : Fin k → Space) (hy : Injective y) (a : V) :
      conj (G k y (update w i.rev a)) = G k (mirror flip y) (update u i (o.star a)) := by
    rw [← realG E hy,mirUpdate,Fin.rev_rev]
    exact removeStars E (flipInj hy) u i _
  have h : HasDerivAt (fun t => conj (G k (slide z i.rev μ t) (update w i.rev v)))
      (conj (G k z (update w i.rev (d μ v)))) 0 :=
    conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ (hd μ v k i.rev w z hz)
  rw [eq z hz,show mirror flip z = x from mirrorTwice x] at h
  have hh : HasDerivAt (fun t => G k (slide x i μ (orient μ * t)) (update u i (o.star v)))
      (G k x (update u i (o.star (d μ v)))) 0 := by
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [slideInj hz i.rev μ] with t ht
    rw [eq _ ht,mirrorSlide,Fin.rev_rev,show mirror flip z = x from mirrorTwice x]
  have ha := hd μ (o.star v) k i u x hx
  have hb : HasDerivAt (fun t : ℝ => orient μ * t) (orient μ) 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).const_mul (orient μ)
  have hc := ha.scomp_of_eq (0:ℝ) hb (by simp)
  rw [MultilinearMap.map_update_smul,smul_eq_mul,← Complex.real_smul]
  exact hh.unique hc

theorem scale {a b : V} (h : Same G a b) (c : ℂ) : Same G (c • a) (c • b) := by
  apply same_iff.mpr
  intro k i u x hx
  rw [MultilinearMap.map_update_smul,MultilinearMap.map_update_smul,eqSlot h hx]

theorem adjComm (E : RightAngles o G) (hd : Derives G d) (L : VarLaws o G d D) (μ : Fin 4) (v : V) :
    Same G (o.adjointVariation D (d μ v)) (d μ (o.adjointVariation D v)) := by
  have a := ((dPar E hd μ v).star E).trans (dStar E hd μ (o.par v))
  have b := (a.var L).star E
  have c : Same G (D (d μ (o.star (o.par v)))) (d μ (D (o.star (o.par v)))) := L.comm _ _
  have e := scale ((c.star E).trans (dStar E hd μ (D (o.star (o.par v))))) (orient μ)
  rw [smul_smul, show (orient μ : ℂ) * orient μ = 1 by unfold orient; split <;> simp,one_smul] at e
  rw [map_smul, map_smulₛₗ, conj_ofReal] at b
  simpa only [Ops.adjointVariation,LinearMap.neg_apply,LinearMap.comp_apply,map_neg] using (b.trans e).neg

theorem adjLaws (E : RightAngles o G) (hd : Derives G d) (L : VarLaws o G d D) :
    VarLaws o G d (o.adjointVariation D) := by
  refine ⟨fun v hv => ?_, fun v => ?_, adjComm E hd L⟩
  · have h := E.null_star _ (L.null _ (E.null_star _ (E.null_rot (-1,-1) _ hv)))
    intro k i u x hx
    change G k x (update u i (-o.star (D (o.star (o.par v))))) = 0
    rw [MultilinearMap.map_update_neg,Ops.par,h k i u x hx,neg_zero]
  · have h := adjHit E L v
    change IsNull G (o.par (o.adjointVariation D v) + -o.star (D (o.star (o.par (o.par v)))))
    rw [twice,← sub_eq_add_neg]
    exact h

end Variation

/-- The odd conserved flux and its adjoint preserve null labels and commute with derivatives. -/
theorem varNode : VarNode := by
  intro V _ _ o G d J D E hd h
  have B := Variation.cutoffLaw E hd h
  have L : VarLaws o G d D :=
    ⟨Variation.null B, Variation.odd E B h.odd, Variation.comm E hd B⟩
  exact ⟨L,Variation.adjLaws E hd L⟩

end
end TargetReconstruction.Cone
