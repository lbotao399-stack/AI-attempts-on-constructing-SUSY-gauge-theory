import ActualOldE2ForceWilsonCarrierDirectionalPrice432
import ActualOldNativeRotorSmooth432
import XuGap.ActualU1AdjointAlgebraU01

/-! Actual true positive four-link plaquette incidence. The
single stored rotor position and signed group prefix are
derived from the literal native retained positive plaquette
read, not an independent chosen tangent. Source only. -/
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01 XuGap.Measured
open XuGap.ActualU1AdjointAlgebraU01
open scoped BigOperators Matrix Matrix.L2OpNorm
noncomputable section
variable {n:ℕ}[NeZero n]

def actualOldPlaquetteStoredKey432(p:OldPlaquetteIndex n):Fin 4→Link n:=
  ![(p.1,p.2.1),(advance p.1 p.2.1,p.2.2),
    (advance p.1 p.2.2,p.2.1),(p.1,p.2.2)]

def actualOldPlaquetteReadPositive432(i:Fin 4):Bool:=i.val<2

/-- Four literal keys are distinct in every nontrivial
physical period and true sorted positive plane. Inverse reads
are still identified by their stored positive key. -/
theorem actualOldAdvanceNeSelf432(hn:1<n)(x:Site n)(μ:Fin 4):advance x μ≠x:=by
  intro h
  have he:=congrArg (fun y:Site n=>(coord y μ).val) h
  fin_cases μ <;>
    simp [advance,coord,Fin.val_add] at he <;>
    omega

theorem actualOldPlaquetteStoredKey_injective432(hn:1<n)(p:OldPlaquetteIndex n)
    (hp:p.2.1<p.2.2):Function.Injective (actualOldPlaquetteStoredKey432 p):=by
  intro i j h
  have hμν:p.2.1≠p.2.2:=ne_of_lt hp
  have hνμ:p.2.2≠p.2.1:=hμν.symm
  have hx:=actualOldAdvanceNeSelf432 hn p.1 p.2.1
  have hy:=actualOldAdvanceNeSelf432 hn p.1 p.2.2
  fin_cases i <;> fin_cases j <;>
    simp_all [actualOldPlaquetteStoredKey432,Prod.mk.injEq]

theorem actualOldPhysicalDensityHitUniquePosition432(hn:1<n)
    (e:Link n)(p:OldPlaquetteIndex n)(hp:p∈actualOldPhysicalDensityHitRoster e):
    ∃!i:Fin 4,actualOldPlaquetteStoredKey432 p i=e:=by
  have h:=Finset.mem_filter.mp hp
  have he:e∈actualOldPlaquetteRead p:=h.2.2
  have hEx:∃i:Fin 4,actualOldPlaquetteStoredKey432 p i=e:=by
    simp [actualOldPlaquetteRead] at he
    rcases he with h|h|h|h
    · exact ⟨0,by simpa [actualOldPlaquetteStoredKey432] using h.symm⟩
    · exact ⟨1,by simpa [actualOldPlaquetteStoredKey432] using h.symm⟩
    · exact ⟨2,by simpa [actualOldPlaquetteStoredKey432] using h.symm⟩
    · exact ⟨3,by simpa [actualOldPlaquetteStoredKey432] using h.symm⟩
  obtain ⟨i,hi⟩:=hEx
  exact ⟨i,hi,fun j hj=>actualOldPlaquetteStoredKey_injective432 hn p h.2.1 (hj.trans hi.symm)⟩

/-- True group prefix immediately to the LEFT of the rotor
in the actual ordered plaquette product. At inverse reads
the factor itself comes first, then the inverse rotor. -/
def actualOldPlaquetteRotorPrefix432(U:Config n)(p:OldPlaquetteIndex n):Fin 4→SU2:=
  ![1,U (p.1,p.2.1),
    U (p.1,p.2.1)*U (advance p.1 p.2.1,p.2.2)*(U (advance p.1 p.2.2,p.2.1))⁻¹,
    U (p.1,p.2.1)*U (advance p.1 p.2.1,p.2.2)*(U (advance p.1 p.2.2,p.2.1))⁻¹*
      (U (p.1,p.2.2))⁻¹]

def actualOldPlaquetteRotorSignedTime432(i:Fin 4)(τ:ℝ):ℝ:=
  if actualOldPlaquetteReadPositive432 i then τ else -τ

theorem actualOldRotorStarNeg432(a:Fin 3)(τ:ℝ):
    star (rotor a τ)=rotor a (-τ):=by
  unfold rotor
  simp [Real.cos_neg,Real.sin_neg,colorBasis_skew,star_smul]

/-- Exact physical orbit on one real retained incidence:
conjugate the actual signed rotor by its true prefix,
then multiply the original plaquette value. -/
theorem actualOldPlaquetteRotorOrbit432(hn:1<n)(U:Config n)(p:OldPlaquetteIndex n)
    (hp:p.2.1<p.2.2)(i:Fin 4)(a:Fin 3)(τ:ℝ):
    plaquette ((colorRotation (actualOldPlaquetteStoredKey432 p i) a).flow.move τ U)
      p.1 p.2.1 p.2.2=
    fundamental (actualOldPlaquetteRotorPrefix432 U p i)*
      rotor a (actualOldPlaquetteRotorSignedTime432 i τ)*
      star (fundamental (actualOldPlaquetteRotorPrefix432 U p i))*
      plaquette U p.1 p.2.1 p.2.2:=by
  have hi:=actualOldPlaquetteStoredKey_injective432 hn p hp
  -- four unique stored reads; the last two are inverse
  -- reads, so the actual prefix contains that factor.
  fin_cases i <;>
    simp [plaquette,actualOldRotorFundamental432,actualOldPlaquetteStoredKey432,
      actualOldPlaquetteRotorPrefix432,actualOldPlaquetteRotorSignedTime432,
      actualOldPlaquetteReadPositive432,fun j h=>hi h,fund_mul,fund_inv,fund_one,
      star_mul,actualOldRotorStarNeg432,mul_assoc,fund_unitaryL,fund_unitaryR]

end
end XuGap.ActualMicroscopicRowsU01
