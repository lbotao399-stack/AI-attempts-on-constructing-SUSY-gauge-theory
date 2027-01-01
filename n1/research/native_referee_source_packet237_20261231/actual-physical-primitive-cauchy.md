# Actual narrow-slab Cauchy premise from finite compact primitive and positive spectral derivative budget

Native 1D finite IBP verified by root: actual-native-leaves/ActualCompactPrimitiveIBP432.lean SHA 9c0760c41b877fa330b03df25aa0b7754d99eb0df28ebda0e34a5cb77acf82fa; .olean SHA 28f896cdfbbf93e3c13e6cbbfb7b240adb262a3adda8d3442d8cd3a14a32726b; log SHA 14aec2fb74690aa64500583df0bcc9de530f56fe858fc1c721c4294a45179c11; PASS2 actualCompactPrimitiveStep and actualCompactPrimitiveFinite standard axioms. This is scalar interval identity only. Actual spectral donor a9f0f110... all finite positive moment lists, literal physical padded derivative source /agent_notes/lattice/ActualTargetPaddedSpectralDerivative432-source-port-dec31.md independently U10 accepted but full native derivative recurrence uncompiled. Actual centered physical read /agent_notes/lattice/ActualSelectedCenteredSharpRead432-source-patch-dec31.md, U10 accepted §§4–8. Same actual broad W/H, no final Aδ or point hypothesis used in the Cauchy premise.

## 1. Primitive choice with one extra derivative, exact actual 16-term decomposition
Fix δ>0, actual v, choose narrow e=ℓ/(2m0)<δ/8. Fδ(v,g) unique physical centered append on actual broad H, bounded by Cδ,v size_r g. Its every fixed directional differentiated test map on one cube (common spare support) is bounded by C_{α,δ,v} size_r g, from actual two-sided positive residual spectral derivatives, no unheated point. Choose even m≥r+3 (one more than earlier minimum), q(t)=χ(t)t^{m−1}/(m−1)! and physical compact primitives b1=q on t≥0 and 0 elsewhere, b0=−q^(m) on t≥0 and 0 elsewhere. Both C^{r+1}_c now (b1 C^{m−2}, b0 smooth); all supports inside tiny cube. For b:Fin4→Bool (exactly 16), p_b=∏_{j=0}^3 b_{b_j}(x_j), α_b(j)=m if b_j=true else0. Choose one ordered occurrence list w_b with repetitions m of axis j for each b_j true. Actual common normalized η_n as prior actualSharpMollifierSequence; h_n=1/(n+1), positive shrink.

Define Q_b,n=p_b*η_n, a genuine smooth compact Schwartz test (convolution with η_n smooth, fixed compact p_b; support sum). Eventually all Q_b,n supported inside common local cube K because p_b tiny and h_n→0. Its derivatives also supported there. Tensor the compiled scalar IBP identity (apply to each coordinate with other coords frozen, then compact Fubini) gives EXACT η_n=Σ_b D_{w_b}Q_b,n. This uses derivative on η_n factor first, and derivative of convolution always commutes with the fixed shift (all smooth). Fδ linear on these same-support profiles (actual dense reflected reads), so actual L_n=Fδ(v,η_n)=Σ_b T_b,n, T_b,n=Fδ(v,D_{w_b}Q_b,n). No arbitrary A or point limit, and each term actual physical same centered read.

## 2. Quantitative test-pair C^r error (stronger than uniform continuity)
Because each p_b∈C^{r+1}_c, every D^j p_b for j≤r has globally bounded Fréchet derivative norm, say M_b≥max_{j≤r} sup_x ||D^{j+1}p_b||, finite compact support. Thus each D^j p_b is M_b-Lipschitz by mean value on convex univ. Differentiate convolution in p_b factor up to r: D^j Q_b,n(x)=∫ D^j p_b(x−y) η_n(y)dy, exact dominated compact differentiation (derivative C^{r+1} bounded). η_n nonnegative mass1, support radius h_n. The probability norm bound yields ||D^j Q_b,n(x)−D^j p_b(x)||≤M_b h_n, uniform x and j≤r. Hence ||D^j(Q_b,n−Q_b,k)(x)||≤M_b(h_n+h_k) by triangle and linearity of iterated derivative. Taking exact unweighted Schwartz seminorm size_r (finite max of order 0..r) gives size_r(Q_b,n−Q_b,k)≤M_b(h_n+h_k). This avoids any completed C^r space or extending Fδ to nonsmooth profiles: all differences Q_b,n−Q_b,k are actual smooth compact tests. It suffices for Cauchy of actual physical L sequence. No need uniform derivative in arbitrary test sets, only fixed finite primitives.

Native actual seminorm conversion leaf reuses compact PASS2 source actualHalfDisjoinedShiftContinuity432 (Seminorm.finset_sup_apply_le, SchwartzMap.seminorm_le_bound, iteratedFDeriv_sub_apply). Source-only:
```lean
import ActualHalfDisjoinedShiftContinuity432
namespace TargetReconstruction.Periodic.Chain.Broad
open Paper TargetReconstruction.Periodic TargetReconstruction.Periodic.Chain
open scoped SchwartzMap ContDiff
noncomputable section

theorem actualPrimitivePairSize (r : ℕ) (f g : Test) (C : ℝ)
    (hC : 0≤C)
    (h : ∀ j≤r,∀ x : Space,
      ‖iteratedFDeriv ℝ j (⇑f) x-iteratedFDeriv ℝ j (⇑g) x‖≤C) :
    size r (f-g)≤C := by
  refine Seminorm.finset_sup_apply_le hC fun j hj=>?_
  have hjr : j≤r := by
    have hmem := Finset.mem_range.mp hj
    omega
  refine SchwartzMap.seminorm_le_bound ℂ 0 j _ hC fun x=>?_
  change ‖x‖^0*‖iteratedFDeriv ℝ j (⇑(f-g)) x‖≤C
  rw [pow_zero,one_mul]
  change ‖iteratedFDeriv ℝ j ((⇑f)-(⇑g)) x‖≤C
  rw [iteratedFDeriv_sub_apply (f.smooth _).contDiffAt (g.smooth _).contDiffAt]
  exact h j hjr x
end
end TargetReconstruction.Periodic.Chain.Broad
#print axioms TargetReconstruction.Periodic.Chain.Broad.actualPrimitivePairSize
```
Exact size r source unchanged; no arbitrary seminorm topology introduced. This lemma's physical antecedent h is supplied by fixed compact primitive convolution above, not by any assumed final point smoothness.

## 3. Actual operator Cauchy estimate, no use completeness yet
For all sufficiently large n,k (common N0 cube support, 16 sectors), physical linearity and actual derivative cap yield
  ||T_b,n−T_b,k|| = ||Fδ(v,D_{w_b}(Q_b,n−Q_b,k))||
                 ≤ C_b size_r(Q_b,n−Q_b,k)
                 ≤ C_b M_b (h_n+h_k).
Therefore ||L_n−L_k|| ≤ (Σ_b C_b M_b)(h_n+h_k) →0.
The exact finite decomposition gives CauchySeq L even if finitely many initial L_n were set to 0 outside allowed cube. Completeness of bounded operators then constructs Aδ, not used in this Cauchy proof. This is sharper than merely existence of limit from completed C^r maps.

Raw Mathlib-only finite sum leaf, source-only. It encodes the literal sixteen-sector estimate and no operator limit. Finite index uses Bool^Fin4, not arbitrary unrelated paths. For replay, can extract with only a generic Banach target (same actual operator norm instance in application), no Paper import; this is a small exact analytic leaf.
```lean
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Filter
open scoped BigOperators Topology
namespace ActualPhysicalPrimitiveCauchy
noncomputable section
variable {E : Type*} [NormedAddCommGroup E]

abbrev Sector := Fin 4→Bool

theorem actualSharpSixteenCauchy
    (L : ℕ→E) (T : Sector→ℕ→E) (h : ℕ→ℝ) (C M : Sector→ℝ) (N₀ : ℕ)
    (hh : Tendsto h atTop (𝓝 0)) (hhn : ∀n,0≤h n)
    (hC : ∀b,0≤C b) (hM : ∀b,0≤M b)
    (hexact : ∀n≥N₀,L n=∑ b,T b n)
    (hpaired : ∀ b m n,m≥N₀→n≥N₀→‖T b m-T b n‖≤C b*M b*(h m+h n)) :
    CauchySeq L := by
  let K : ℝ := ∑ b,C b*M b
  have hK : 0≤K := Finset.sum_nonneg fun b _=>mul_nonneg (hC b) (hM b)
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  have he : 0<ε/(2*(K+1)) := by positivity
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hh.eventually (Iio_mem_nhds he))
  refine ⟨max N N₀,?_⟩
  intro m hm n hn
  have hm₀ : m≥N₀ := (le_max_right _ _).trans hm
  have hn₀ : n≥N₀ := (le_max_right _ _).trans hn
  have hm' : h m<ε/(2*(K+1)) := hN m ((le_max_left _ _).trans hm)
  have hn' : h n<ε/(2*(K+1)) := hN n ((le_max_left _ _).trans hn)
  rw [dist_eq_norm,hexact m hm₀,hexact n hn₀,←Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ b,‖T b m-T b n‖ := norm_sum_le _ _
    _ ≤ ∑ b,C b*M b*(h m+h n) := Finset.sum_le_sum fun b _=>hpaired b m n hm₀ hn₀
    _ = K*(h m+h n) := by simp only [K,Finset.sum_mul]
    _ < ε := by
      have hsum : h m+h n<ε/(K+1) := by
        have heq : ε/(2*(K+1))+ε/(2*(K+1))=ε/(K+1) := by ring
        linarith
      have hpos : 0<K+1 := by linarith
      have hmul := (lt_div_iff₀ hpos).mp hsum
      nlinarith [hhn m,hhn n]
end
end ActualPhysicalPrimitiveCauchy
#print axioms ActualPhysicalPrimitiveCauchy.actualSharpSixteenCauchy
```
Import caveat: small available Mathlib modules may differ; root should choose available import closure. Norm_sum_le exact used earlier. For reverse Finset.sum_sub_distrib orientation, states sum differences = difference sums. Final nlinarith uses hmul = (hm+hn)*(K+1)<ε and nonneg hm+hn; exact difference expanded. Literal radii h_n=1/(n+1) from actualSharpMollifierSequence, Tendsto theorem checked earlier. In physical instantiation E=BoundedRow actual broad H, T_b,n exactly Fδ of actual primitive derivative, C_b actual spectral derivative cap × narrow bound, M_b fixed primitive derivative bound, hpaired exact source above. This proves the missing Cauchy antecedent of actualSharpRowsFromPhysicalMollifierCauchy, not an alternate point family.

## 4. Remaining native obligations / actual source closure
Native scalar IBP PASS2 pays 1D calculation. Must still instantiate smooth cutoff q jets, tensor IBP/Fubini, compact supported convolution differentiation and C^{r+1} p_b construction natively. Actual derivative norm/source and centered physical read linearity also native pending despite independent source math acceptance. Above finite pair size and sixteen-Cauchy code target small leaves; no compiler from this lane. The actual complete mathematical chain never invokes final PointLimit, prior kernel, or point-null premise to obtain Cauchy. All closure occurs on same W broad H before A. No score claim.

U10 NARROW ACCEPT (06:52 UTC): m≥r+3 gives both primitives C^{r+1}, tensor 16 exact, smooth compact Q via mollifier, uniform Lipschitz on each derivative of fixed primitive, pair bound actual smooth Q_n−Q_k avoids nonsmooth extension. Exact finite derivative/triangle gives K=Σ C_b M_b≥0 and h_n→0 Cauchy before A. Native syntax no replay. Checked all listed Mathlib standalone imports have .olean in /tmp/mathlib-hot-81a5d257.

## 5. Concrete next native leaf: actual smooth cutoff jets instantiate PASS2
Pinned Mathlib API: IteratedDeriv/Lemmas.lean 427–439 iteratedDeriv_pow, iteratedDeriv_fun_pow_zero, Filter.EventuallyEq.iteratedDeriv_eq; 384–390 iteratedDeriv_div_const. BumpFunction/Basic.lean 137–174 one_of_mem_closedBall, support_eq, tsupport_eq, zero_of_le_dist, eventuallyEq_one. Both requested import oleans available in current hot mathlib. Choose actual cutoff b : ContDiffBump (0:ℝ), rIn=R/4, rOut=R/2. q= b·t^n/n!, smooth, compact radius R/2, polynomial near 0 and zero near R. The derivative chain of q and mollifier φ is then supplied by ContDiff.continuous_iteratedDeriv and differentiable_iteratedDeriv (Defs.lean 285–302) and iteratedDeriv_succ. This binds the already compiled actual finite IBP to literal smooth cutoff q, not arbitrary endpoint jets. Raw exact source candidate below, uncompiled.
```lean
import ActualCompactPrimitiveIBP432
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

open Filter Set MeasureTheory Metric
open scoped Topology ContDiff Interval
namespace ActualCompactPrimitiveIBP
noncomputable section

def actualPrimitiveCutoff (R : ℝ) (hR : 0<R) : ContDiffBump (0:ℝ) :=
  ⟨R/4,R/2,by positivity,by linarith⟩

def actualPrimitiveQ (R : ℝ) (hR : 0<R) (n : ℕ) (t : ℝ) : ℝ :=
  actualPrimitiveCutoff R hR t * (t^n/(n.factorial:ℝ))

theorem actualPrimitiveQCutoffJets (R : ℝ) (hR : 0<R) (n : ℕ) :
    ContDiff ℝ ∞ (actualPrimitiveQ R hR n) ∧
    tsupport (actualPrimitiveQ R hR n)⊆closedBall (0:ℝ) (R/2) ∧
    (∀ j,iteratedDeriv j (actualPrimitiveQ R hR n) R=0) ∧
    (∀ j<n,iteratedDeriv j (actualPrimitiveQ R hR n) 0=0) ∧
    iteratedDeriv n (actualPrimitiveQ R hR n) 0=1 := by
  let b := actualPrimitiveCutoff R hR
  let q := actualPrimitiveQ R hR n
  have hq : ContDiff ℝ ∞ q := by
    exact b.contDiff.mul ((contDiff_id.pow n).div_const (n.factorial:ℝ))
  have hs : tsupport q⊆closedBall (0:ℝ) (R/2) := by
    refine closure_minimal ?_ isClosed_closedBall
    intro t ht
    by_contra hn
    have hnot : t∉Function.support b := by
      intro hb
      exact hn (by simpa [b,actualPrimitiveCutoff] using (subset_tsupport b hb))
    have hb0 : b t=0 := notMem_support.mp hnot
    exact ht (by simp [q,actualPrimitiveQ,b,hb0])
  have hnear0 : q=ᶠ[𝓝 (0:ℝ)] fun t:ℝ=>t^n/(n.factorial:ℝ) := by
    filter_upwards [b.eventuallyEq_one] with t ht
    change b t*(t^n/(n.factorial:ℝ))=_
    rw [ht,one_mul]
  have hnearR : q=ᶠ[𝓝 R] (fun _ : ℝ=>0) := by
    have hmem : R∈(closedBall (0:ℝ) (R/2))ᶜ := by
      simp [Metric.mem_closedBall,Real.dist_eq,abs_of_pos hR]
      linarith
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hmem] with t ht
    exact image_eq_zero_of_notMem_tsupport (fun hin=>ht (hs hin))
  refine ⟨hq,hs,?_,?_,?_⟩
  · intro j
    rw [hnearR.iteratedDeriv_eq j]
    simp
  · intro j hj
    rw [hnear0.iteratedDeriv_eq j,iteratedDeriv_div_const,iteratedDeriv_fun_pow_zero]
    simp [ne_of_lt hj]
  · rw [hnear0.iteratedDeriv_eq n,iteratedDeriv_div_const,iteratedDeriv_fun_pow_zero]
    simp [Nat.factorial_ne_zero]

theorem actualCompactCutoffIBP (R : ℝ) (hR : 0<R) (n : ℕ)
    (φ : ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ) (x : ℝ) :
    (∫ t in (0:ℝ)..R,actualPrimitiveQ R hR n t*iteratedDeriv (n+1) φ (x-t))=
      φ x+∫ t in (0:ℝ)..R,iteratedDeriv (n+1) (actualPrimitiveQ R hR n) t*φ (x-t) := by
  obtain ⟨hq,_,hRj,h0j,hn⟩ := actualPrimitiveQCutoffJets R hR n
  have hd (f : ℝ→ℝ) (hf : ContDiff ℝ ∞ f) (j : ℕ) (t : ℝ) :
      HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j+1) f t) t := by
    rw [iteratedDeriv_succ]
    exact (hf.differentiable_iteratedDeriv j (by simp) t).hasDerivAt
  have h := actualCompactPrimitiveFinite
    (fun j=>iteratedDeriv j (actualPrimitiveQ R hR n)) (fun j=>iteratedDeriv j φ)
    R x n (fun j=>hq.continuous_iteratedDeriv j (by simp))
    (fun j=>hφ.continuous_iteratedDeriv j (by simp)) (hd _ hq) (hd _ hφ)
    (fun j _=>hRj j) h0j hn
  simpa only [iteratedDeriv_zero] using h
end
end ActualCompactPrimitiveIBP
#print axioms ActualCompactPrimitiveIBP.actualPrimitiveQCutoffJets
#print axioms ActualCompactPrimitiveIBP.actualCompactCutoffIBP
```
Syntax caveats: `tsupport` support subset proof may use direct q=0 outside ball via b.zero_of_le_dist; if hu term unfolds b wrongly, use exact `b.tsupport_eq` and change radius. `hmem` simp may close goal without linarith. `notMem_support` lemma spelling inspect (or directly use `not_not.mp` from support). For endpoint n, use `div_self` with exact_mod_cast Nat.factorial_ne_zero n to prove real denominator nonzero; simp may already know positivity. Actual smooth-jet binding is a new concrete physical primitive leaf; half-axis C^{r+1} gluing and tensor convolution remain to code. Native not replayed.
