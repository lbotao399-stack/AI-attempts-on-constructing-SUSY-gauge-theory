import OriginalActualMixedHeldLog432
import OriginalActualHeldMixedBell432
import Mathlib.Tactic
/-! The log-jet inserted in the Bell score is the literal original
held log density at zero order and the ordered determinant/quadratic/
Haar derivative at every nonempty list. No arbitrary log jet remains. -/
noncomputable section
open Matrix Filter Topology
namespace XuGap.OriginalActualMixedHeldLogBell432
open OriginalActualMixedHeldLog432 OriginalActualHeldMixedBell432
variable {M:Type*} {I H:Type} [Fintype I] [DecidableEq I] [Fintype H]

def fullLogJets (α:ℂ)(C Q:List M→ℝ→Matrix I I ℝ)(Z:List M→ℝ→I→ℝ)
    (j:H→List M→ℝ→ℝ)(l:List M)(t:ℝ):ℂ:=
  if h:l=[] then fullHeldLog α (C []) (Q []) (Z []) (fun h=>j h []) t
  else logJet α (fun k=>C k t) (fun k=>Q k t) (fun k=>Z k t) (fun h k=>j h k t) l.dropLast (l.getLast h)

theorem fullLogJets_step (α:ℂ)(C Q:List M→ℝ→Matrix I I ℝ)(Z:List M→ℝ→I→ℝ)
    (j:H→List M→ℝ→ℝ)(a:M)(s:ℝ)(l:List M)
    (hC:∀p u v,HasDerivAt (fun t=>C p t u v) (C (a::p) s u v) s)
    (hQ:∀p u v,HasDerivAt (fun t=>Q p t u v) (Q (a::p) s u v) s)
    (hZ:∀p u,HasDerivAt (fun t=>Z p t u) (Z (a::p) s u) s)
    (hJ:∀h p,HasDerivAt (j h p) (j h (a::p) s) s)
    (hpos:∀h,0<j h [] s)(hInv:C [] s*Q [] s=1)(hDet:(C [] s).det≠0):
    HasDerivAt (fullLogJets α C Q Z j l) (fullLogJets α C Q Z j (a::l) s) s:=by
  cases l with
  | nil=>
    have he:fullLogJets α C Q Z j []=fullHeldLog α (C []) (Q []) (Z []) (fun h=>j h []):=by
      funext t
      simp [fullLogJets]
    rw [he]
    simpa [fullLogJets] using logJet_first α C Q Z j a s (hC []) hQ hZ (fun h=>hJ h []) hpos hInv hDet
  | cons b p=>
    have he:fullLogJets α C Q Z j (b::p)=fun t=>logJet α (fun k=>C k t) (fun k=>Q k t)
        (fun k=>Z k t) (fun h k=>j h k t) (b::p).dropLast ((b::p).getLast (List.cons_ne_nil b p)):=by
      funext t
      simp [fullLogJets]
    rw [he]
    simpa [fullLogJets,List.dropLast_cons_of_ne_nil (List.cons_ne_nil b p)] using
      logJet_curve α C Q Z j a ((b::p).getLast (List.cons_ne_nil b p)) s (b::p).dropLast hC hQ hZ hJ hpos

theorem actual_full_mixed_held_density (κ α:ℂ)(C Q:List M→ℝ→Matrix I I ℝ)(Z:List M→ℝ→I→ℝ)
    (j:H→List M→ℝ→ℝ)(a:M)(s:ℝ)(l:List M)
    (hC:∀p u v,HasDerivAt (fun t=>C p t u v) (C (a::p) s u v) s)
    (hQ:∀p u v,HasDerivAt (fun t=>Q p t u v) (Q (a::p) s u v) s)
    (hZ:∀p u,HasDerivAt (fun t=>Z p t u) (Z (a::p) s u) s)
    (hJ:∀h p,HasDerivAt (j h p) (j h (a::p) s) s)
    (hpos:∀h,0<j h [] s)(hInv:C [] s*Q [] s=1)(hDet:(C [] s).det≠0):
    let F:=fullLogJets α C Q Z j
    HasDerivAt (fun t=>κ*Complex.exp (F [] t)*blockSum (fun b=>F b t) (partitions l))
      (κ*Complex.exp (F [] s)*blockSum (fun b=>F b s) (partitions (a::l))) s:=by
  dsimp only
  have h:=fun p=>fullLogJets_step α C Q Z j a s p hC hQ hZ hJ hpos hInv hDet
  exact actual_mixed_score_step κ (fullLogJets α C Q Z j) s a l (h []) (fun _ _ p _=>h p)

end XuGap.OriginalActualMixedHeldLogBell432
#print axioms XuGap.OriginalActualMixedHeldLogBell432.fullLogJets_step
#print axioms XuGap.OriginalActualMixedHeldLogBell432.actual_full_mixed_held_density
