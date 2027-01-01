import GoT.Proof.TransferSupport
import GoT.Lib.Smear

/-!
# Field transfer between different spectral filters

Adapted from GoT.Proof.TransferSupport, especially symbol_ker and
elt_ker. The test on the outgoing vector can be arbitrary. Only the
incoming vector needs to be fixed by its filter. This allows one to
lower a tilted energy and to iterate on the smooth domain.
-/

noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace GoT.FourierTransform GoT.LineDeriv
open Complex Matrix Filter Topology MeasureTheory
open GoT GoT.PoincareRep GoT.Band GoT.TransferSupport

namespace SectorGap.Frequency

def pairKernel (b c : Test) (s : E4) : Test :=
  SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) (rf b) (TransferSupport.cj (tr s (rf c)))

theorem pairKernel_apply (b c : Test) (s z : E4) : pairKernel b c s z = b (-z) * conj (c (s - z)) := by
  change b (-z) * conj (c (-(z - s))) = _
  rw [neg_sub]

/-- Its symbol lives on the differences of points of the support. -/
theorem symbol_pairKernel (b c : Test) (s p : E4)
    (d : ∀ q r, symbol c q ≠ 0 → symbol b r ≠ 0 → p ≠ q - r) : symbol (pairKernel b c s) p = 0 := by
  refine symbol_mul_zero _ (rf b) (TransferSupport.cj (tr s (rf c))) (fun x => rfl) p fun q => ?_
  by_contra n
  obtain ⟨n1, n2⟩ := mul_ne_zero_iff.mp n
  rw [symbol_rf] at n1
  have n3 : symbol c (p - q) ≠ 0 := fun z => n2 (by
    rw [symbol_cj, symbol_tr, map_zero]
    rw [symbol_rf, neg_neg, z])
  exact d _ _ n3 n1 (by abel)

variable {T : Theory} (h : SYM T)

/-- Smears of the left vector. -/
def left (w : T.U.smooth) (c : Test) : T.U.smooth :=
  ⟨smear T.U c w,smear_mem_smooth T.U c w⟩

theorem smear_left (V : T.L) (w v : T.U.smooth) (c f : Test) (z : E4) :
    elt V (left w c) v f = ∫ s, conj (c (s - z)) * elt V (T.U.move (s - z) w) v f := by
  rw [integral_sub_right_eq_self (fun s => conj (c s) * elt V (T.U.move s w) v f) z, elt_apply]
  change ⟪smear T.U c w, (T.field V f v : T.H)⟫_ℂ = _
  rw [smear_apply]
  rw [← inner_conj_symm, ← integral_inner (T.U.smear_integrable c w), ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only [inner_smul_right, map_mul, inner_conj_symm]
  rfl

include h in
/-- Two different filters act on the left and right. -/
theorem pair_formula (V : T.L) (w v : T.U.smooth) (b c f : Test) (hv : smear T.U b v = v) :
    elt V (left w c) v f = ∫ s, elt V (T.U.move s w) v (conv (pairKernel b c s) f) := by
  obtain ⟨C, S, bd⟩ := vec_bound h V v
  have mv (s z : E4) : T.U.move (s - z) w = T.U.move (-z) (T.U.move s w) := Subtype.ext (by
    change T.U.trans (s - z) (w : T.H) = T.U.trans (-z) (T.U.trans s (w : T.H))
    rw [← T.U.trans_add, neg_add_eq_sub])
  have e1 : elt V (left w c) v f = ∫ z, ∫ s, pairKernel b c s z * elt V (T.U.move s w) v (tr z f) := by
    rw [elt_right h V (left w c) v b f hv]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    change b (-z) * _ = _
    rw [smear_left V w _ c f z, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    change _ = pairKernel b c s z * _
    beta_reduce
    rw [pairKernel_apply, mul_assoc, ← elt_move h, mv]
  have ct := cont_tr (vec V v) S C bd f
  have I : Integrable (Function.uncurry fun s z : E4 =>
      pairKernel b c s z * elt V (T.U.move s w) v (tr z f)) (volume.prod volume) := by
    have a := (int_tr (vec V v) S C bd (rf b) f).norm.convolution_integrand
      (ContinuousLinearMap.mul ℝ ℝ) (c.integrable (μ := volume)).norm
    refine (a.mul_const ‖(w : T.H)‖).mono' ?_ (Eventually.of_forall fun x => ?_)
    · refine Continuous.aestronglyMeasurable ?_
      have c1 : Continuous fun x : E4 × E4 => pairKernel b c x.1 x.2 := by
        simp only [pairKernel_apply]
        have := b.continuous
        exact (this.comp continuous_snd.neg).mul
          (Complex.continuous_conj.comp (c.continuous.comp (continuous_fst.sub continuous_snd)))
      exact c1.mul (((T.U.trans_continuous (w : T.H)).comp continuous_fst).inner
        (ct.comp continuous_snd))
    · obtain ⟨s, z⟩ := x
      change ‖pairKernel b c s z * ⟪T.U.trans s (w : T.H), vec V v (tr z f)⟫_ℂ‖ ≤
        ‖b (-z) • vec V v (tr z f)‖ * ‖c (s - z)‖ * ‖(w : T.H)‖
      have n := norm_inner_le_norm (𝕜 := ℂ) (T.U.trans s (w : T.H)) (vec V v (tr z f))
      rw [LinearIsometryEquiv.norm_map] at n
      rw [pairKernel_apply, norm_mul, norm_mul, RCLike.norm_conj, norm_smul]
      calc _ ≤ ‖b (-z)‖ * ‖c (s - z)‖ * (‖(w : T.H)‖ * ‖vec V v (tr z f)‖) := by gcongr
        _ = _ := by ring
  rw [e1, ← integral_integral_swap I]
  exact integral_congr_ae (Eventually.of_forall fun s => elt_conv h V _ v (pairKernel b c s) f)


include h in
/-- The outgoing smear vanishes if its symbol misses all sums of
incoming momentum and field transfer. -/
theorem filter_zero (V : T.L) (v : T.U.smooth) (b f a : Test)
    (hv : smear T.U b v = v)
    (miss : ∀ p q, symbol f p ≠ 0 → symbol b q ≠ 0 → symbol a (p + q) = 0) :
    smear T.U a (T.field V f v) = 0 := by
  refine Move.eq_zero_of_weak T.U (smear_mem_smooth T.U a _) fun w => ?_
  let c := TransferSupport.cj (rf a)
  have adj := Smear.smear_adjoint T.U c a
    (fun x => by simp only [c,TransferSupport.cj_apply,rf_apply,neg_neg,conj_conj]) w (T.field V f v)
  change ⟪smear T.U c w,(T.field V f v : T.H)⟫_ℂ = ⟪(w : T.H),smear T.U a (T.field V f v)⟫_ℂ at adj
  rw [← adj]
  change elt V (left w c) v f = 0
  rw [pair_formula h V w v b c f hv]
  have z (s : E4) : conv (pairKernel b c s) f = 0 := by
    refine symbol_inj (funext fun p => ?_)
    rw [symbol_conv,show symbol (0 : Test) p = 0 by simp [symbol]]
    by_cases hp : symbol f p = 0
    · rw [hp,mul_zero]
    refine mul_eq_zero_of_left (symbol_pairKernel b c s p ?_) _
    intro q r hq hr e
    apply hq
    have t := miss p r hp hr
    rw [e,sub_add_cancel] at t
    rw [show c = TransferSupport.cj (rf a) from rfl,symbol_cj,symbol_rf,neg_neg,t,map_zero]
  simp only [z,map_zero,integral_zero]

include h in
theorem filter_keep (V : T.L) (v : T.U.smooth) (b f c : Test)
    (hv : smear T.U b v = v)
    (keep : ∀ p q, symbol f p ≠ 0 → symbol b q ≠ 0 → symbol c (p + q) = 1) :
    smear T.U c (T.field V f v) = T.field V f v := by
  apply eq_of_smear T.U
  intro a
  have z := filter_zero h V v b f (conv a c - a) hv (fun p q hp hq => by
    rw [symbol_sub,symbol_conv,keep p q hp hq,mul_one,sub_self])
  rw [smear_sub,smear_conv,sub_eq_zero] at z
  exact z

end SectorGap.Frequency

#print axioms SectorGap.Frequency.pair_formula
#print axioms SectorGap.Frequency.filter_zero
#print axioms SectorGap.Frequency.filter_keep
