import Step05ActualRawTopCurvatureInverse432
import OriginalActualNativePathEdit948

noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948

variable {n:ℕ}[NeZero n]

/-- One literal physical signed square with its actual
prefix. No suffix remains in the relative path ratio. -/
structure RawTopAxialSwapFactor432 where
  pre:List Step
  s:Step
  t:Step

def rawTopAxialSwapGroup432(U:Config n)(x:Site n)(f:RawTopAxialSwapFactor432):SU2:=
  let a:=signedTransport U x f.pre
  let y:=endSigned x f.pre
  a*(stepUnit U y f.s*stepUnit U (stepEnd y f.s) f.t)*
    (stepUnit U y f.t*stepUnit U (stepEnd y f.t) f.s)⁻¹*a⁻¹

theorem rawTopAxialSwapGroupExact432(U:Config n)(x:Site n)(p q:List Step)(s t:Step):
    rawTopAxialSwapGroup432 U x ⟨p,s,t⟩=
      signedTransport U x (p++s::t::q)*(signedTransport U x (p++t::s::q))⁻¹:=by
  rw [signedTransport_append,signedTransport_append]
  simp only [signedTransport,rawTopAxialSwapGroup432,signed_step_comm (endSigned x p) s t]
  group

/-- The actual ordered edit-chain source becomes the ordered
list of physical swap factors; inverse insertions/erasures
are identity and may contribute the empty list. -/
def rawTopAxialChainFactors432 {p q:List Step}:Chain p q→List RawTopAxialSwapFactor432
  | .nil _=>[]
  | .cons (.swap p _ s t) u=>⟨p,s,t⟩::rawTopAxialChainFactors432 u
  | .cons (.cancel _ _ _) u=>rawTopAxialChainFactors432 u
  | .cons (.insert _ _ _) u=>rawTopAxialChainFactors432 u

theorem rawTopAxialChainProduct432(U:Config n)(x:Site n){p q:List Step}(t:Chain p q):
    ((rawTopAxialChainFactors432 t).map (rawTopAxialSwapGroup432 U x)).prod=
      signedTransport U x p*(signedTransport U x q)⁻¹:=by
  induction t with
  | nil p=>simp [rawTopAxialChainFactors432]
  | @cons p q r e u ih=>
    cases e with
    | swap a b s t=>
      simp only [rawTopAxialChainFactors432,List.map_cons,List.prod_cons]
      rw [rawTopAxialSwapGroupExact432 U x a b s t,ih]
      group
    | cancel a b s=>
      simp only [rawTopAxialChainFactors432]
      rw [ih,cancel_path]
    | insert a b s=>
      simp only [rawTopAxialChainFactors432]
      rw [ih,cancel_path]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopAxialSwapGroupExact432
#print axioms Step17Source.Occupied.Marked.rawTopAxialChainProduct432
