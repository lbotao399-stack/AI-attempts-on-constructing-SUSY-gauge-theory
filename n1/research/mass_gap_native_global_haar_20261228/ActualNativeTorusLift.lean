import XuGap.ActualNativeTorusContour
namespace XuGap.ActualNativeTorusLift
noncomputable section
open Function MeasureTheory
open scoped BigOperators
open UnitAddTorus

abbrev Torus:=UnitAddTorus (Fin 4)
abbrev RealArgs:=Fin 4→ℝ

def circleMap (x:RealArgs):Torus:=fun i=>(x i:UnitAddCircle)

theorem circleMap_openQuotient : IsOpenQuotientMap circleMap:=by
  exact IsOpenQuotientMap.piMap (fun _=>QuotientAddGroup.isOpenQuotientMap_mk)

def circleRep (x:Torus):RealArgs:=Classical.choose (circleMap_openQuotient.1 x)

theorem circleRep_right (x:Torus):circleMap (circleRep x)=x:=
  Classical.choose_spec (circleMap_openQuotient.1 x)

theorem sameCircle_int_shift (p q:RealArgs) (h:circleMap p=circleMap q):
    ∃ n:Fin 4→ℤ, p=fun i=>q i+(n i:ℝ):=by
  have he(i:Fin 4): (p i:UnitAddCircle)=(q i:UnitAddCircle):=congrFun h i
  have hh(i:Fin 4):∃ n:ℤ,p i=q i+(n:ℝ):=by
    have hi:=he i
    rw [QuotientAddGroup.eq,AddSubgroup.mem_zmultiples_iff] at hi
    obtain ⟨n,hn⟩:=hi
    rw [zsmul_eq_mul,mul_one] at hn
    refine ⟨-n,?_⟩
    push_cast
    linarith
  choose n hn using hh
  exact ⟨n,funext hn⟩

def liftTorus (f:RealArgs→ℂ) : Torus→ℂ :=fun x=>f (circleRep x)

theorem liftTorus_apply (f:RealArgs→ℂ)
    (hper:∀ (p:RealArgs) (n:Fin 4→ℤ),f (fun i=>p i+(n i:ℝ))=f p)
    (p:RealArgs):liftTorus f (circleMap p)=f p:=by
  obtain ⟨n,hn⟩:=sameCircle_int_shift (circleRep (circleMap p)) p (circleRep_right _)
  unfold liftTorus
  rw [hn,hper]

theorem liftTorus_continuous (f:RealArgs→ℂ) (hf:Continuous f)
    (hper:∀ (p:RealArgs) (n:Fin 4→ℤ),f (fun i=>p i+(n i:ℝ))=f p):
    Continuous (liftTorus f):=by
  apply circleMap_openQuotient.isQuotientMap.continuous_iff.mpr
  have he:liftTorus f ∘ circleMap=f:=funext (liftTorus_apply f hper)
  rw [he]
  exact hf

/-- Continuous original torus symbol from a genuine periodic
real-argument function, not a chosen representative fit. -/
def liftTorusContinuous (f:RealArgs→ℂ) (hf:Continuous f)
    (hper:∀ (p:RealArgs) (n:Fin 4→ℤ),f (fun i=>p i+(n i:ℝ))=f p):C(Torus,ℂ):=
  ⟨liftTorus f,liftTorus_continuous f hf hper⟩

#print axioms XuGap.ActualNativeTorusLift.circleMap_openQuotient
#print axioms XuGap.ActualNativeTorusLift.circleRep_right
#print axioms XuGap.ActualNativeTorusLift.sameCircle_int_shift
#print axioms XuGap.ActualNativeTorusLift.liftTorus_apply
#print axioms XuGap.ActualNativeTorusLift.liftTorus_continuous
#print axioms XuGap.ActualNativeTorusLift.liftTorusContinuous
end
end XuGap.ActualNativeTorusLift
