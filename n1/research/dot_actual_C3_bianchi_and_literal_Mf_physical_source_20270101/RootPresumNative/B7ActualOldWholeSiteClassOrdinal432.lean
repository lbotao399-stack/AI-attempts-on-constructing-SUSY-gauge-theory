import Mathlib.Data.Fintype.EquivFin

/-! Finite numbered ordinal source for actual whole-site
tensor classes. A class contains genuine owner, signed
physical site, original list side and any extra original
source identity. The fibre ordinal is proof-only, not a
new coordinate-dependent eligibility decision. Actual
source equivalence under simultaneous fibre relabeling
remains explicit. Native source only. -/
namespace Step17Source.Occupied.Marked
noncomputable section
variable {k:ℕ}{Class:Type}[Fintype Class][DecidableEq Class]
variable (f:Fin k→Class)

abbrev ActualOldWholeSiteClassFiber432(c:Class):Type:=
  {i:Fin k // f i=c}

abbrev ActualOldWholeSiteClassLeg432:Type:=
  Σc:Class,Fin (Fintype.card (ActualOldWholeSiteClassFiber432 f c))

def actualOldWholeSiteClassOrdinal432(c:Class):
    ActualOldWholeSiteClassFiber432 f c≃Fin (Fintype.card (ActualOldWholeSiteClassFiber432 f c)):=
  Fintype.equivFin _

def actualOldWholeSiteClassLegEquiv432:
    Fin k≃ActualOldWholeSiteClassLeg432 f :=
  (Equiv.sigmaFiberEquiv f).symm.trans
    (Equiv.sigmaCongrRight (actualOldWholeSiteClassOrdinal432 f))

@[simp] theorem actualOldWholeSiteClassLegClass432(i:Fin k):
    (actualOldWholeSiteClassLegEquiv432 f i).1=f i:=rfl

/-- The complete physical class multiplicities determine
the ordinal leg space. Actual spin/color choices supplied
by two distinct coordinate resolutions can be compared
without claiming equality of their numerical coefficients. -/
def actualOldWholeSiteClassLegTransport432 {k':ℕ}(g:Fin k'→Class)
    (h:∀c,Fintype.card (ActualOldWholeSiteClassFiber432 f c)=
      Fintype.card (ActualOldWholeSiteClassFiber432 g c)):
    ActualOldWholeSiteClassLeg432 f≃ActualOldWholeSiteClassLeg432 g where
  toFun c:=⟨c.1,Fin.cast (h c.1) c.2⟩
  invFun c:=⟨c.1,Fin.cast (h c.1).symm c.2⟩
  left_inv:=by rintro ⟨c,i⟩;simp
  right_inv:=by rintro ⟨c,i⟩;simp

def actualOldWholeSiteClassCoordinateResolutionTransport432 {k':ℕ}(g:Fin k'→Class)
    (h:∀c,Fintype.card (ActualOldWholeSiteClassFiber432 f c)=
      Fintype.card (ActualOldWholeSiteClassFiber432 g c)):
    Fin k≃Fin k':=
  (actualOldWholeSiteClassLegEquiv432 f).trans
    ((actualOldWholeSiteClassLegTransport432 f g h).trans
      (actualOldWholeSiteClassLegEquiv432 g).symm)

theorem actualOldWholeSiteClassCoordinateResolutionClass432 {k':ℕ}(g:Fin k'→Class)
    (h:∀c,Fintype.card (ActualOldWholeSiteClassFiber432 f c)=
      Fintype.card (ActualOldWholeSiteClassFiber432 g c))(i:Fin k):
    g (actualOldWholeSiteClassCoordinateResolutionTransport432 f g h i)=f i:=by
  let c:=actualOldWholeSiteClassLegTransport432 f g h (actualOldWholeSiteClassLegEquiv432 f i)
  change g ((actualOldWholeSiteClassLegEquiv432 g).symm c)=f i
  have he:=congrArg Sigma.fst ((actualOldWholeSiteClassLegEquiv432 g).apply_symm_apply c)
  rw [actualOldWholeSiteClassLegClass432] at he
  exact he

end
end Step17Source.Occupied.Marked
