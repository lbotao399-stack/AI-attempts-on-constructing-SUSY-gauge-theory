import CommonRing.RegisteredCurl
import CommonRing.OriginCurrent
import CommonRing.OriginUnit
import XuGap.ActualFZAnchorsFromCommonClasses

/-! The compact Ferrara–Zumino multiplet is constructed on the original scalar,
the unital origin matrix and the four measured currents. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 3400000
set_option maxRecDepth 5400

variable {H W Λ V : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup W] [Module ℂ W] [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    [AddCommGroup V] [Module ℂ V] {A : CurlLine V} {F : ThinCurrent A}
    {G : ActualRNU18Registry J W Λ} {q bar : Fin 2 → Module.End ℂ W}
    (L : MatrixLabels G.sector) (b : RegistryWard G q bar)
    (T : ThinAction F q bar) (U : ThinShell F.density)

structure CurrentEntries (G : ActualRNU18Registry J W Λ) (T : ThinAction F q bar) where
  one : W
  unit : ∀ j k u v, originMatrix G.sector (false,one) j k u v =
    ⟪J.resolution.band j u,J.resolution.band k v⟫_ℂ
  same : ∀ w, (G.F.conjugate (true,w)).2 = (G.F.conjugate (false,w)).2
  fixed : ∀ i j, G.a G.z (T.current i j) = T.current i j
  real : ∀ i j k l u v, originMatrix G.sector (false,T.current j i) k l u v =
    conj (originMatrix G.sector (false,T.current i j) l k v u)
  offset : ℂ

variable (R : CurrentEntries G T)

def measuredAnchors : ActualFreeFZAnchors G.sector.fields :=
  actualFreeFZAnchors_fromCommonClasses G.sector.fields b.labels L.smear (fun _ _ _ => rfl)
    b.parity q bar (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (T.send F.φ) T.current
    (fun i j => origin_reality L b.parity R.same _ _ (R.fixed i j) (R.fixed j i) (R.real i j))
    F.cX R.offset F.anomaly T.chiral T.trace
    (registeredStar G (T.send F.φ)) R.one (T.seed U)
    (registered_conjugate b.parity R.same _ _) (unit_of_matrix G.sector _ R.unit)
    (registered_curl L b T U)

theorem measuredAnchors.current (i j : Fin 2) :
    (measuredAnchors L b T U R).J i j = Finsupp.single (false,T.current i j) 1 := rfl

theorem measuredAnchors.scalar (f : OriginalRealCompactTest) :
    L.smear f false (T.send F.φ) = ((measuredAnchors L b T U R).fz f).scalar := rfl

theorem measuredAnchors.unit (f : OriginalRealCompactTest) :
    L.smear f false R.one = (∫ x, f.val x) • 1 := unit_of_matrix G.sector _ R.unit f

#print axioms XuGap.NativeSchwartz.CurrentEntries
#print axioms XuGap.NativeSchwartz.measuredAnchors
#print axioms XuGap.NativeSchwartz.measuredAnchors.current
#print axioms XuGap.NativeSchwartz.measuredAnchors.scalar
#print axioms XuGap.NativeSchwartz.measuredAnchors.unit
end XuGap.NativeSchwartz
