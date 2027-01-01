import ActualOldRegisteredStructuralPathReads432
import OriginalActualLocalGaugeComparison851

/-! Literal finite cut physical same-level row/column absolute
sum price. Distinct retained lift labels before absolute; true
periodic endpoint unique per lift in BOTH directions. No volume
factor. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualLocalGaugeComparison851
open scoped BigOperators Matrix
noncomputable section
variable {n:ℕ}[NeZero n]
variable {A B:Type}[Fintype A][Fintype B]

theorem actualOldGaugeTransportAbs432(U:Config n)(x:Site n)(p:List Step)(ca cb:Fin 3):
    |gaugeTransportEntry U x p ca cb|≤1:=by
  unfold gaugeTransportEntry
  simpa [Complex.norm_real,Real.norm_eq_abs] using adjColor_norm_le_one (signedTransport U x p) ca cb

theorem actualOldSameLevelEntryAbs432(F:FlatSymbol A B)(U:Config n)(R:ℕ)
    (x y:Site n)(a:A)(b:B)(ca cb:Fin 3):
    |actualCanonicalGaugeCoefficient F U R x y a b ca cb|≤
    ∑u:Fin 4→Fin (2*R+1),if endSigned x (canonicalRoute (boundedLiftVector R u))=y then
      |actualPhysicalFourierCoefficient F (boundedLiftVector R u) a b| else 0:=by
  classical
  unfold actualCanonicalGaugeCoefficient
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro u _
  dsimp
  split
  · rename_i hc
    simp only [if_pos hc.2,abs_mul]
    exact (mul_le_mul_of_nonneg_left (actualOldGaugeTransportAbs432 U x _ ca cb)
      (abs_nonneg _)).trans_eq (mul_one _)
  · split <;> simp

theorem actualOldSameLevelPhysicalRowAbs432(F:FlatSymbol A B)(U:Config n)(R:ℕ)
    (x:Site n)(a:A)(ca:Fin 3):
    ∑y:Site n,∑b:B,∑cb:Fin 3,|actualCanonicalGaugeCoefficient F U R x y a b ca cb|≤
    3*(∑u:Fin 4→Fin (2*R+1),∑b:B,|actualPhysicalFourierCoefficient F (boundedLiftVector R u) a b|):=by
  classical
  calc
    _≤∑y:Site n,∑b:B,∑cb:Fin 3,∑u:Fin 4→Fin (2*R+1),
      if endSigned x (canonicalRoute (boundedLiftVector R u))=y then
        |actualPhysicalFourierCoefficient F (boundedLiftVector R u) a b| else 0:=
      Finset.sum_le_sum (fun y _=>Finset.sum_le_sum (fun b _=>
        Finset.sum_le_sum (fun cb _=>actualOldSameLevelEntryAbs432 F U R x y a b ca cb)))
    _=3*(∑u:Fin 4→Fin (2*R+1),∑b:B,|actualPhysicalFourierCoefficient F (boundedLiftVector R u) a b|):=by
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_comm (s:=Finset.univ) (t:=(Finset.univ:Finset (Fin 4→Fin (2*R+1))))]
      simp [Finset.sum_ite_eq',Finset.sum_const,nsmul_eq_mul,Finset.mul_sum,mul_comm]

theorem actualOldEndpointPathInjective432(p:List Step):Function.Injective (fun x:Site n=>endSigned x p):=by
  intro x y he
  have hh:=congrArg (fun z:Site n=>endSigned z (reverseGaugeRoute p)) he
  simpa [actualGaugeReverseEnd] using hh

theorem actualOldSameLevelPhysicalColumnAbs432(F:FlatSymbol A B)(U:Config n)(R:ℕ)
    (y:Site n)(b:B)(cb:Fin 3):
    ∑x:Site n,∑a:A,∑ca:Fin 3,|actualCanonicalGaugeCoefficient F U R x y a b ca cb|≤
    3*(∑u:Fin 4→Fin (2*R+1),∑a:A,|actualPhysicalFourierCoefficient F (boundedLiftVector R u) a b|):=by
  classical
  have hh:∀u:Fin 4→Fin (2*R+1),∀a:A,
      (∑x:Site n,if endSigned x (canonicalRoute (boundedLiftVector R u))=y then
        |actualPhysicalFourierCoefficient F (boundedLiftVector R u) a b| else 0)≤
      |actualPhysicalFourierCoefficient F (boundedLiftVector R u) a b|:=by
    intro u a
    let s:=Finset.univ.filter (fun x:Site n=>endSigned x (canonicalRoute (boundedLiftVector R u))=y)
    have hs:s.card≤1:=by
      apply Finset.card_le_one.mpr
      intro x hx z hz
      apply actualOldEndpointPathInjective432 _
      exact (Finset.mem_filter.mp hx).2.trans ((Finset.mem_filter.mp hz).2.symm)
    rw [←Finset.sum_filter]
    change (∑x∈s,|actualPhysicalFourierCoefficient F (boundedLiftVector R u) a b|)≤_
    rw [Finset.sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (abs_nonneg _)).trans_eq (one_mul _)
  calc
    _≤∑x:Site n,∑a:A,∑ca:Fin 3,∑u:Fin 4→Fin (2*R+1),
      if endSigned x (canonicalRoute (boundedLiftVector R u))=y then
        |actualPhysicalFourierCoefficient F (boundedLiftVector R u) a b| else 0:=
      Finset.sum_le_sum (fun x _=>Finset.sum_le_sum (fun a _=>
        Finset.sum_le_sum (fun ca _=>actualOldSameLevelEntryAbs432 F U R x y a b ca cb)))
    _=∑u:Fin 4→Fin (2*R+1),∑a:A,∑ca:Fin 3,∑x:Site n,
      if endSigned x (canonicalRoute (boundedLiftVector R u))=y then
        |actualPhysicalFourierCoefficient F (boundedLiftVector R u) a b| else 0:=by
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_comm (s:=(Finset.univ:Finset (Site n)))]
      rw [Finset.sum_comm]
    _≤_:=by
      simp_rw [Finset.sum_const,nsmul_eq_mul]
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro u _
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun a _=>mul_le_mul_of_nonneg_left (hh u a) (by norm_num))

end
end Step17Source.Occupied.Marked
