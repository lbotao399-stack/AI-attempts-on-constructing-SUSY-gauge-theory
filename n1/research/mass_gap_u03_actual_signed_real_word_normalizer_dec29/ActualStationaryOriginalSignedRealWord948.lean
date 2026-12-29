import XuGap.ActualStationaryUnitaryWordDerivs948
import XuGap.ActualStationaryPathForceJets948
import Mathlib.Analysis.Calculus.Deriv.Star

/-! Actual original signed path occurrence list for curved real link
functions, preserving true reverse endpoint and anti-linear adjoint.
Adjoint derivative is entrywise real-linear, no new marks. -/
noncomputable section
namespace XuGap.ActualStationaryOriginalSignedRealWord948
open XuGap.NativePTransitions947
open XuGap.ActualMagneticSignedPaths
open XuGap.ActualMagneticPathTransport
open XuGap.ActualStationaryPathForceJets948 (occurrences)
open XuGap.ActualStationaryUnitaryWordDerivs948
variable {A:Type*} [NormedRing A] [StarRing A]

def starJet (e:LinkJet (A:=A)):LinkJet (A:=A):=
  ⟨fun t=>star (e.f t),fun t=>star (e.d1 t),fun t=>star (e.d2 t),fun t=>star (e.d3 t)⟩

def signedJet (F:Site→Fin 4→LinkJet (A:=A)) (x:Site) (s:Step):LinkJet (A:=A):=
  if s.2 then F x s.1 else starJet (F (x+stepVector s) s.1)

def actualJets (F:Site→Fin 4→LinkJet (A:=A)) (x:Site) (p:List Step):List (LinkJet (A:=A)):=
  (occurrences x p).map (fun e=>signedJet F e.1 e.2)

theorem actual_length (F:Site→Fin 4→LinkJet (A:=A)) (x:Site) (p:List Step):
    (actualJets F x p).length=p.length:=by
  unfold actualJets
  rw [List.length_map]
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>simp [occurrences,ih]

theorem actual_word (F:Site→Fin 4→LinkJet (A:=A)) (x:Site) (p:List Step) (t:ℝ):
    word (actualJets F x p) t=
      pathTransport stepVector (fun y s=>(signedJet F y s).f t) x p:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    change (signedJet F x s).f t*word (actualJets F (x+stepVector s) p) t =
      (signedJet F x s).f t*pathTransport stepVector (fun y s=>(signedJet F y s).f t) (x+stepVector s) p
    rw [ih]

variable [NormedAlgebra ℝ A] [ContinuousStar A] [StarModule ℝ A]

theorem signed_derivs (F:Site→Fin 4→LinkJet (A:=A)) (x:Site) (s:Step) (t:ℝ)
    (h:∀ y i,HasDerivAt (F y i).f ((F y i).d1 t) t)
    (h1:∀ y i,HasDerivAt (F y i).d1 ((F y i).d2 t) t)
    (h2:∀ y i,HasDerivAt (F y i).d2 ((F y i).d3 t) t):
    let e:=signedJet F x s
    HasDerivAt e.f (e.d1 t) t ∧ HasDerivAt e.d1 (e.d2 t) t ∧ HasDerivAt e.d2 (e.d3 t) t:=by
  rcases s with ⟨i,b⟩
  cases b
  · exact ⟨(h _ _).star,(h1 _ _).star,(h2 _ _).star⟩
  · exact ⟨h _ _,h1 _ _,h2 _ _⟩

omit [NormedAlgebra ℝ A] [ContinuousStar A] [StarModule ℝ A] in
theorem signed_norms [NormedStarGroup A] (F:Site→Fin 4→LinkJet (A:=A)) (x:Site) (s:Step) (t M:ℝ)
    (h:∀ y i,‖(F y i).f t‖≤1) (h1:∀ y i,‖(F y i).d1 t‖≤M)
    (h2:∀ y i,‖(F y i).d2 t‖≤M^2) (h3:∀ y i,‖(F y i).d3 t‖≤M^3):
    let e:=signedJet F x s
    ‖e.f t‖≤1 ∧ ‖e.d1 t‖≤M ∧ ‖e.d2 t‖≤M^2 ∧ ‖e.d3 t‖≤M^3:=by
  rcases s with ⟨i,b⟩
  cases b
  · simpa [signedJet,starJet,norm_star] using And.intro (h (x+stepVector (i,false)) i)
      (And.intro (h1 (x+stepVector (i,false)) i) (And.intro (h2 (x+stepVector (i,false)) i) (h3 (x+stepVector (i,false)) i)))
  · exact ⟨h _ _,h1 _ _,h2 _ _,h3 _ _⟩

end XuGap.ActualStationaryOriginalSignedRealWord948
end
#print axioms XuGap.ActualStationaryOriginalSignedRealWord948.actual_length
#print axioms XuGap.ActualStationaryOriginalSignedRealWord948.actual_word
#print axioms XuGap.ActualStationaryOriginalSignedRealWord948.signed_derivs
#print axioms XuGap.ActualStationaryOriginalSignedRealWord948.signed_norms
