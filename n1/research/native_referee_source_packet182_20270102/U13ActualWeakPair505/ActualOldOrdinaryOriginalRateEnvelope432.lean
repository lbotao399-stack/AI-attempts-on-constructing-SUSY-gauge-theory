import ActualOldOrdinaryOriginalRatePairMass432
/-! The literal paired original path bank envelope at three exact
rate slots a,2a,4a, with grouped mass at a. Multiplication and
adjoint use only the original reserve and same actual weak
plaquette field. No independent rate-refitted coefficients. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open XuGap.ActualReplicaPlaquette851 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualNativeCurvatureChord851
open scoped Matrix BigOperators ENNReal
set_option maxHeartbeats 1300000
variable {N:ℕ}[NeZero N]{I J K Read:Type}
variable {x:I→Fin 4→ZMod N}{y:J→Fin 4→ZMod N}{z:K→Fin 4→ZMod N}
namespace ActualOldOrdinaryOriginalRatePair432

structure Envelope(A:ActualOldOrdinaryOriginalRatePair432 x y Read)
    (U:Config N)(readF:((Fin 4→ZMod N)×Fin 4)→List Read)(a:ℝ)(m e:ℝ≥0∞):Prop where
  raw0:actualOldOrdinaryPathMassCap432 (A.raw a) m
  raw2:actualOldOrdinaryPathMassCap432 (A.raw (2*a)) m
  raw4:actualOldOrdinaryPathMassCap432 (A.raw (2*(2*a))) m
  flat0:actualOldOrdinaryPathMassCap432 (A.flat a) m
  flat2:actualOldOrdinaryPathMassCap432 (A.flat (2*a)) m
  flat4:actualOldOrdinaryPathMassCap432 (A.flat (2*(2*a))) m
  grp:actualOldOrdinaryPathMassCap432 (A.grouped U readF a) e

theorem massCapAdd {A B:ActualCountableColorPath I J Read}(a b:ℝ≥0∞)
    (ha:actualOldOrdinaryPathMassCap432 A a)(hb:actualOldOrdinaryPathMassCap432 B b):
    actualOldOrdinaryPathMassCap432 (A.add B) (a+b):=by
  constructor
  · intro i c;rw [ActualCountableColorPath.positiveRowMass_add];exact add_le_add (ha.1 i c) (hb.1 i c)
  · intro j e;rw [ActualCountableColorPath.positiveColumnMass_add];exact add_le_add (ha.2 j e) (hb.2 j e)

theorem massCapScale {A:ActualCountableColorPath I J Read}(b:ℝ≥0∞)(c:ℂ)
    (ha:actualOldOrdinaryPathMassCap432 A b):actualOldOrdinaryPathMassCap432 (A.scale c) (ENNReal.ofReal ‖c‖*b):=by
  constructor
  · intro i e;rw [ActualCountableColorPath.positiveRowMass_scale];exact mul_le_mul_left' (ha.1 i e) _
  · intro j e;rw [ActualCountableColorPath.positiveColumnMass_scale];exact mul_le_mul_left' (ha.2 j e) _

theorem Envelope.add {A B:ActualOldOrdinaryOriginalRatePair432 x y Read}
    {U:Config N}{readF}{a:ℝ}{m n p q:ℝ≥0∞}
    (hA:Envelope A U readF a m p)(hB:Envelope B U readF a n q):
    Envelope (A.add B) U readF a (m+n) (p+q) where
  raw0:=massCapAdd m n hA.raw0 hB.raw0
  raw2:=massCapAdd m n hA.raw2 hB.raw2
  raw4:=massCapAdd m n hA.raw4 hB.raw4
  flat0:=massCapAdd m n hA.flat0 hB.flat0
  flat2:=massCapAdd m n hA.flat2 hB.flat2
  flat4:=massCapAdd m n hA.flat4 hB.flat4
  grp:=groupedAddMass A B U readF a p q hA.grp hB.grp

theorem Envelope.mul {A:ActualOldOrdinaryOriginalRatePair432 x y Read}
    {B:ActualOldOrdinaryOriginalRatePair432 y z Read}
    {U:Config N}{readF}{a T:ℝ}{m n p q:ℝ≥0∞}
    (ha:0<a)(hT:0≤T)(hWeak:∀v:XuGap.ActualFiniteSU2OverlapU01.Site N,∀i j:Fin 4,chord (plaquetteGroup U v i j)≤T)
    (hA:Envelope A U readF a m p)(hB:Envelope B U readF a n q):
    Envelope (A.mul B) U readF a (m*n)
      (3*(3*(3*p)*(3*n)+3*(3*m)*(3*q)+ENNReal.ofReal (4*T*(6/a)^2)*(3*m)*(3*n))) where
  raw0:=actualOldOrdinaryPathMassCapMul432 _ _ m n hA.raw0 hB.raw0
  raw2:=actualOldOrdinaryPathMassCapMul432 _ _ m n hA.raw2 hB.raw2
  raw4:=actualOldOrdinaryPathMassCapMul432 _ _ m n hA.raw4 hB.raw4
  flat0:=actualOldOrdinaryPathMassCapMul432 _ _ m n hA.flat0 hB.flat0
  flat2:=actualOldOrdinaryPathMassCapMul432 _ _ m n hA.flat2 hB.flat2
  flat4:=actualOldOrdinaryPathMassCapMul432 _ _ m n hA.flat4 hB.flat4
  grp:=groupedMulMass A B U readF a T ha hT hWeak p q n m m n hA.grp hB.grp hB.raw2 hA.flat2 hA.flat4 hB.flat4

theorem Envelope.adj {A:ActualOldOrdinaryOriginalRatePair432 x y Read}
    {U:Config N}{readF}{a T:ℝ}{m p:ℝ≥0∞}
    (ha:0<a)(hT:0≤T)(hWeak:∀v:XuGap.ActualFiniteSU2OverlapU01.Site N,∀i j:Fin 4,chord (plaquetteGroup U v i j)≤T)
    (hA:Envelope A U readF a m p):
    Envelope A.adj U readF a m (p+3*ENNReal.ofReal (4*T*(6/a)^2)*(3*m)) where
  raw0:=actualOldOrdinaryPathMassCapAdj432 _ _ hA.raw0
  raw2:=actualOldOrdinaryPathMassCapAdj432 _ _ hA.raw2
  raw4:=actualOldOrdinaryPathMassCapAdj432 _ _ hA.raw4
  flat0:=actualOldOrdinaryPathMassCapAdj432 _ _ hA.flat0
  flat2:=actualOldOrdinaryPathMassCapAdj432 _ _ hA.flat2
  flat4:=actualOldOrdinaryPathMassCapAdj432 _ _ hA.flat4
  grp:=groupedAdjMass A U readF a T ha hT hWeak p m hA.grp hA.flat4

theorem Envelope.scale {A:ActualOldOrdinaryOriginalRatePair432 x y Read}
    {U:Config N}{readF}{a:ℝ}{m p:ℝ≥0∞}(c:ℂ)(hA:Envelope A U readF a m p):
    Envelope (A.scale c c) U readF a (ENNReal.ofReal ‖c‖*m) (ENNReal.ofReal ‖c‖*p) where
  raw0:=massCapScale m c hA.raw0
  raw2:=massCapScale m c hA.raw2
  raw4:=massCapScale m c hA.raw4
  flat0:=massCapScale m c hA.flat0
  flat2:=massCapScale m c hA.flat2
  flat4:=massCapScale m c hA.flat4
  grp:=groupedScaleMass A U readF a c p hA.grp

theorem Envelope.one [Fintype I][DecidableEq I](x:I→Fin 4→ZMod N)
    (U:Config N)(readF:((Fin 4→ZMod N)×Fin 4)→List Read)(a:ℝ):
    Envelope (ActualOldOrdinaryOriginalRatePair432.one x Read) U readF a 1 0:=by
  have hO:actualOldOrdinaryPathMassCap432 (ActualCountableColorPath.one:ActualCountableColorPath I I Read) 1:=
    ⟨fun i c=>(ActualCountableColorPath.positiveRowMass_one i c).le,fun j e=>(ActualCountableColorPath.positiveColumnMass_one j e).le⟩
  refine ⟨hO,hO,hO,hO,hO,hO,?_,?_⟩
  · intro i c
    unfold ActualCountableColorPath.positiveRowMass grouped ActualOldOrdinaryOriginalRatePair432.one
    simp only [actualOldOrdinaryOriginalGroupedOneZero432,tsum_zero,le_refl]
  · intro j e
    unfold ActualCountableColorPath.positiveColumnMass grouped ActualOldOrdinaryOriginalRatePair432.one
    simp only [actualOldOrdinaryOriginalGroupedOneZero432,tsum_zero,le_refl]
end ActualOldOrdinaryOriginalRatePair432
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.ActualOldOrdinaryOriginalRatePair432.Envelope.add
#print axioms Step17Source.Occupied.Marked.ActualOldOrdinaryOriginalRatePair432.Envelope.mul
#print axioms Step17Source.Occupied.Marked.ActualOldOrdinaryOriginalRatePair432.Envelope.adj
#print axioms Step17Source.Occupied.Marked.ActualOldOrdinaryOriginalRatePair432.Envelope.scale
#print axioms Step17Source.Occupied.Marked.ActualOldOrdinaryOriginalRatePair432.Envelope.one
