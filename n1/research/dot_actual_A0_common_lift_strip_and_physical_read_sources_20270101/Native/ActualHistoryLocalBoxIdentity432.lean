import ActualHistoryCompactBoxCore432
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Convex.Basic

/-! Exact finite four-coordinate holomorphic identity on an actual
local rectangular principal patch. Equality on its real section
extends one coordinate at a time via 1D isolated-zero theorem.
No assertion of global equality outside the actual overlap. -/
noncomputable section
set_option maxHeartbeats 2500000
namespace Step17Source.Occupied.HardTwo
open Set Complex
open scoped BigOperators Topology

def actualHistoryComplexRectangle432 (a b w:ℝ):Set ℂ:=
  {z|a<z.re ∧ z.re<b ∧ -w<z.im ∧ z.im<w}

theorem actualHistoryRectanglePreconnected432 (a b w:ℝ):
    IsPreconnected (actualHistoryComplexRectangle432 a b w):=by
  have hEq:actualHistoryComplexRectangle432 a b w=
    Complex.reCLM.toLinearMap ⁻¹' Set.Ioo a b∩
      Complex.imCLM.toLinearMap ⁻¹' Set.Ioo (-w) w:=by
    ext z
    simp [actualHistoryComplexRectangle432,and_assoc]
  rw [hEq]
  exact (((convex_Ioo a b).linear_preimage Complex.reCLM.toLinearMap).inter
    ((convex_Ioo (-w) w).linear_preimage Complex.imCLM.toLinearMap)).isPreconnected

/-- One-coordinate identity theorem with an explicit accumulating
sequence of genuine real points (metric-closure proof). -/
theorem actualHistoryRectangleIdentity432
    (f g:ℂ→ℂ)(a b w:ℝ)(hab:a<b)(hw:0<w)
    (hf:AnalyticOnNhd ℂ f (actualHistoryComplexRectangle432 a b w))
    (hg:AnalyticOnNhd ℂ g (actualHistoryComplexRectangle432 a b w))
    (hReal:∀x∈Set.Ioo a b,f (x:ℂ)=g (x:ℂ)):
    Set.EqOn f g (actualHistoryComplexRectangle432 a b w):=by
  let r:ℝ:=(a+b)/2
  have hr:r∈Set.Ioo a b:=by dsimp [r]; constructor <;> linarith
  have h0:(r:ℂ)∈actualHistoryComplexRectangle432 a b w:=by
    simpa [actualHistoryComplexRectangle432,hw] using hr
  have hacc:(r:ℂ)∈closure ({z:ℂ|f z=g z}\{(r:ℂ)}):=by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    let d:=min (ε/2) ((b-r)/2)
    have hd:0<d:=lt_min (by positivity) (by linarith [hr.2])
    have hdr:r+d∈Set.Ioo a b:=by
      constructor
      · linarith [hr.1]
      · have hdmax:d≤(b-r)/2:=min_le_right _ _
        linarith [hr.2]
    refine ⟨((r+d:ℝ):ℂ),⟨hReal _ hdr,?_⟩,?_⟩
    · have hne:r+d≠r:=by linarith
      simpa using hne
    · have hdist:dist ((r+d:ℝ):ℂ) (r:ℂ)=d:=by
        rw [dist_eq_norm,←Complex.ofReal_sub,Complex.norm_real,
          show r+d-r=d by ring,Real.norm_eq_abs,abs_of_nonneg hd.le]
      have hdist':dist (r:ℂ) ((r+d:ℝ):ℂ)=d:=by rw [dist_comm,hdist]
      have hdmax:d≤ε/2:=min_le_left _ _
      first | rw [hdist] <;> linarith | rw [hdist'] <;> linarith
  exact hf.eqOn_of_preconnected_of_mem_closure hg
    (actualHistoryRectanglePreconnected432 a b w) h0 hacc

def actualHistoryOpenRectBox432 (a b:Fin 4→ℝ)(w:ℝ):Set HistMomentum:=
  {p|∀i,p i∈actualHistoryComplexRectangle432 (a i) (b i) w}

def actualHistoryPartialComplex432 (S:Finset (Fin 4))(p:HistMomentum):HistMomentum:=
  fun i=>if i∈S then p i else ((p i).re:ℂ)

theorem actualHistoryPartialComplexMem432
    (a b:Fin 4→ℝ)(w:ℝ)(hw:0<w)(S:Finset (Fin 4))
    (p:HistMomentum)(hp:p∈actualHistoryOpenRectBox432 a b w):
    actualHistoryPartialComplex432 S p∈actualHistoryOpenRectBox432 a b w:=by
  intro i
  by_cases hi:i∈S
  · simpa [actualHistoryPartialComplex432,hi] using hp i
  · have h:=hp i
    simpa [actualHistoryPartialComplex432,hi,actualHistoryComplexRectangle432,hw] using
      (show a i<(p i).re ∧ (p i).re<b i from ⟨h.1,h.2.1⟩)

theorem actualHistoryUpdateAnalytic432 (p:HistMomentum)(i:Fin 4)(t:ℂ):
    AnalyticAt ℂ (fun z:ℂ=>Function.update p i z) t:=by
  apply analyticAt_pi_iff.mpr
  intro j
  by_cases hj:j=i
  · subst j
    simp only [Function.update_self]
    exact analyticAt_id
  · simpa [Function.update_of_ne hj] using
      (analyticAt_const : AnalyticAt ℂ (fun _:ℂ=>p j) t)

/-- Actual four physical axes. Holomorphic identity follows
from real-section equality by successively complexifying slots. -/
theorem actualHistoryFourAxisBoxIdentity432
    (f g:HistMomentum→ℂ)(a b:Fin 4→ℝ)(w:ℝ)
    (hab:∀i,a i<b i)(hw:0<w)
    (hf:AnalyticOnNhd ℂ f (actualHistoryOpenRectBox432 a b w))
    (hg:AnalyticOnNhd ℂ g (actualHistoryOpenRectBox432 a b w))
    (hReal:∀p∈actualHistoryOpenRectBox432 a b w,
      (∀i,(p i).im=0)→f p=g p):
    Set.EqOn f g (actualHistoryOpenRectBox432 a b w):=by
  classical
  have hS:∀S:Finset (Fin 4),∀p∈actualHistoryOpenRectBox432 a b w,
      f (actualHistoryPartialComplex432 S p)=g (actualHistoryPartialComplex432 S p):=by
    intro S
    induction S using Finset.induction_on with
    | empty=>
      intro p hp
      apply hReal _ (actualHistoryPartialComplexMem432 a b w hw _ p hp)
      intro i
      simp [actualHistoryPartialComplex432]
    | @insert i S hi ih=>
      intro p hp
      let base:=actualHistoryPartialComplex432 S p
      let F:=fun t:ℂ=>f (Function.update base i t)
      let G:=fun t:ℂ=>g (Function.update base i t)
      have hbase:base∈actualHistoryOpenRectBox432 a b w:=
        actualHistoryPartialComplexMem432 a b w hw S p hp
      have hMem (t:ℂ)(ht:t∈actualHistoryComplexRectangle432 (a i) (b i) w):
          Function.update base i t∈actualHistoryOpenRectBox432 a b w:=by
        intro j
        by_cases hj:j=i
        · subst j; simpa using ht
        · simpa [Function.update_of_ne hj] using hbase j
      have hF:AnalyticOnNhd ℂ F (actualHistoryComplexRectangle432 (a i) (b i) w):=
        fun t ht=>(hf _ (hMem t ht)).comp (actualHistoryUpdateAnalytic432 base i t)
      have hG:AnalyticOnNhd ℂ G (actualHistoryComplexRectangle432 (a i) (b i) w):=
        fun t ht=>(hg _ (hMem t ht)).comp (actualHistoryUpdateAnalytic432 base i t)
      have hRealLine:∀x∈Set.Ioo (a i) (b i),F (x:ℂ)=G (x:ℂ):=by
        intro x hx
        let p':=Function.update p i (x:ℂ)
        have hp':p'∈actualHistoryOpenRectBox432 a b w:=by
          intro j
          by_cases hj:j=i
          · subst j
            simpa [p',actualHistoryComplexRectangle432,hw] using hx
          · simpa [p',Function.update_of_ne hj] using hp j
        have he:actualHistoryPartialComplex432 S p'=Function.update base i (x:ℂ):=by
          funext j
          by_cases hj:j=i
          · subst j; simp [p',base,actualHistoryPartialComplex432,hi]
          · simp [p',base,actualHistoryPartialComplex432,Function.update_of_ne hj,hj]
        simpa [F,G,he] using ih p' hp'
      have ht:=actualHistoryRectangleIdentity432 F G (a i) (b i) w (hab i) hw hF hG hRealLine
      have he:actualHistoryPartialComplex432 (insert i S) p=Function.update base i (p i):=by
        funext j
        by_cases hj:j=i
        · subst j; simp [base,actualHistoryPartialComplex432]
        · simp [base,actualHistoryPartialComplex432,Function.update_of_ne hj,hj]
      rw [he]
      exact ht (hp i)
  intro p hp
  have hu:actualHistoryPartialComplex432 Finset.univ p=p:=by
    funext i; simp [actualHistoryPartialComplex432]
  simpa only [hu] using hS Finset.univ p hp

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistoryFourAxisBoxIdentity432
