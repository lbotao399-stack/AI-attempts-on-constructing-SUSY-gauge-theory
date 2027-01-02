import OriginalActualFullGramEnergy851
import Mathlib.Analysis.Matrix.Order
import Mathlib.Topology.Instances.Matrix
/-! The actual identity-completed selected Gram has an open
positive branch along the original external marked trajectories.
Only the positive good-side extension is needed; no derivative of
a raw clipped scalar or movement of its fixed window mask. -/
noncomputable section
namespace XuGap.ActualFullGramEnergy851
open Matrix XuGap.Sprint19 ActualSelectedGramWindowBinding851
open scoped BigOperators Topology
open Filter
variable {I G R X M:Type}[Fintype G][DecidableEq G][Fintype R]

theorem actualFullSelectedGramPSD432(w:Windows I G)(A:Rows G R):
    (fullSelectedGram w A).PosSemidef:=by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (fullGramHermitian w A)
  intro u
  simp only [star_trivial] 
  rw [actualGramEnergy]
  positivity

theorem actualFullSelectedGramEntryContinuous432(w:Windows I G)
    (A:ℝ→Rows G R)(x:ℝ)(hL:∀r i,ContinuousAt (fun t=>(A t).L r i) x)
    (i j:G):ContinuousAt (fun t=>fullSelectedGram w (A t) i j) x:=by
  unfold fullSelectedGram
  apply ContinuousAt.add _ continuousAt_const
  have hcoeff(r:R)(k:G):ContinuousAt (fun t=>w.coeff (A t) r k) x:=by
    unfold Windows.coeff
    split
    · exact hL r k
    · exact continuousAt_const
  classical
  have hsum(s:Finset R):ContinuousAt
      (fun t:ℝ=>∑r∈s,w.coeff (A t) r i*w.coeff (A t) r j) x:=by
    induction s using Finset.induction_on with
    | empty=>simpa using (continuousAt_const : ContinuousAt (fun _ : ℝ=>(0:ℝ)) x)
    | @insert r s hr ih=>
      simp only [Finset.sum_insert hr]
      exact ((hcoeff r i).mul (hcoeff r j)).add ih
  exact hsum Finset.univ

theorem actualFullSelectedGramDetContinuous432(w:Windows I G)
    (A:ℝ→Rows G R)(x:ℝ)(hL:∀r i,ContinuousAt (fun t=>(A t).L r i) x):
    ContinuousAt (fun t=>(fullSelectedGram w (A t)).det) x:=by
  have hmat:ContinuousAt (fun t=>fullSelectedGram w (A t)) x:=by
    apply continuousAt_pi.2
    intro i
    apply continuousAt_pi.2
    intro j
    exact actualFullSelectedGramEntryContinuous432 w A x hL i j
  have hdet:Continuous (fun B:Matrix G G ℝ=>B.det):=continuous_id.matrix_det
  exact hdet.continuousAt.comp hmat

def actualPositiveGramBranch432(w:Windows I G)(A:X→Rows G R)(D:Set X):Set X:=
  {V|V∈D ∧ (fullSelectedGram w (A V)).PosDef}

theorem actualPositiveGramBranchStay432(w:Windows I G)(A:X→Rows G R)(D:Set X)
    (curve:M→X→ℝ→X)(hzero:∀a V,curve a V 0=V)
    (hstay:∀a V,V∈D→∀ᶠ s:ℝ in 𝓝 0,curve a V s∈D)
    (hL:∀a V,V∈D→∀r i,ContinuousAt (fun t=>(A (curve a V t)).L r i) 0)
    (a:M)(V:X)(hV:V∈actualPositiveGramBranch432 w A D):
    ∀ᶠ s:ℝ in 𝓝 0,curve a V s∈actualPositiveGramBranch432 w A D:=by
  rcases hV with ⟨hD,hpos⟩
  have hdet:(fullSelectedGram w (A V)).det≠0:=
    ((actualFullSelectedGramPSD432 w (A V)).posDef_iff_det_ne_zero).mp hpos
  have hcont:=actualFullSelectedGramDetContinuous432 w (fun t=>A (curve a V t)) 0
    (hL a V hD)
  have hdet0:(fullSelectedGram w (A (curve a V 0))).det≠0:=by rw [hzero];exact hdet
  have hn:∀ᶠ s:ℝ in 𝓝 0,(fullSelectedGram w (A (curve a V s))).det≠0:=
    hcont.eventually_ne hdet0
  filter_upwards [hstay a V hD,hn] with s hs hds
  exact ⟨hs,((actualFullSelectedGramPSD432 w (A (curve a V s))).posDef_iff_det_ne_zero).mpr hds⟩
end XuGap.ActualFullGramEnergy851
#print axioms XuGap.ActualFullGramEnergy851.actualFullSelectedGramPSD432
#print axioms XuGap.ActualFullGramEnergy851.actualPositiveGramBranchStay432
