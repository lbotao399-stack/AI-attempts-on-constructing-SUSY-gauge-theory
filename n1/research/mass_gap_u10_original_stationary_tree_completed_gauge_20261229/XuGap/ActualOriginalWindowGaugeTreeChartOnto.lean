import XuGap.ActualOriginalWindowGaugeChartDimension
namespace XuGap
noncomputable section
open Matrix
open scoped Matrix
variable {a b s m r:Type} [Fintype a] [Fintype b] [Fintype s] [Fintype m] [Fintype r] [DecidableEq s]
/-- Original linear root-tree chart onto the actual fine slice.
The actual slice embedding J obeys zero on tree bonds; the same
fine transverse and root lift matrices give every u. Root correction
is the literal path sum, not a fitted coordinate map. -/
theorem actualWindowGaugeTreeChartOnto
    (J:Matrix b a ℝ) (V:Matrix a m ℝ) (G:Matrix a r ℝ)
    (Vt:Matrix b m ℝ) (df:Matrix b s ℝ) (P:Matrix s m ℝ) (F:Matrix s r ℝ)
    (Li:Matrix s s ℝ) (hLi:(df.transpose*df)*Li=1)
    (hJV:J*V=Vt+df*P) (hJG:J*G=df*F)
    (hJ:Function.Injective J.mulVec)
    (hVt:∀v:b→ℝ,df.transpose.mulVec v=0→∃ c:m→ℝ,Vt.mulVec c=v)
    (edge:s→s→Prop) (bond:s→s → b) (rt:s → r) (rootSite:r → s)
    (path:s → List b)
    (hpath:∀ x,Relation.ReflTransGen edge x (rootSite (rt x)))
    (hroot:∀ k,rt (rootSite k)=k ∧ path (rootSite k)=[])
    (hStep : ∀ (x y : s), edge x y → rt x = rt y ∧ path x = (bond x y) :: path y)
    (hgrad : ∀ (φ : s → ℝ) (x y : s), edge x y → df.mulVec φ (bond x y) = φ y - φ x)
    (hTree : ∀ (u : a → ℝ) (x y : s), edge x y → J.mulVec u (bond x y) = 0)
    (hP:∀ c:m→ℝ,P.mulVec c=actualWindowGaugeTreeLift rt path (Vt.mulVec c) 0)
    (hF:∀ f:r→ℝ,F.mulVec f=f∘rt):
    Function.Surjective (fun z:(m→ℝ)×(r→ℝ)=>V.mulVec z.1+G.mulVec z.2):=by
  intro u
  let z:=J.mulVec u
  let v:=actualWindowGaugeTransverse df Li z
  let φ:=actualWindowGaugePotential df Li z
  obtain ⟨hv,hdec⟩:=actualWindowGaugeTransverseDecomposition df Li hLi z
  obtain ⟨c,hc⟩:=hVt v hv
  let f:=φ∘rootSite
  let ψ:=actualWindowGaugeTreeLift rt path v f
  let δ:=φ-ψ
  have hzero:∀ x y,edge x y→δ x=δ y:=by
    intro x y he
    have h1:=congrFun hdec (bond x y)
    change v (bond x y)+df.mulVec φ (bond x y)=z (bond x y) at h1
    rw [hgrad φ x y he] at h1
    have hz:z (bond x y)=0:=hTree u x y he
    rw [hz] at h1
    have h2:=actualWindowGaugeTreeLift_edge rt path v f x y (bond x y) (hStep x y he).1 (hStep x y he).2
    change v (bond x y)+(ψ y-ψ x)=0 at h2
    change φ x-ψ x=φ y-ψ y
    linarith
  have hδ:=actualWindowGaugeTreePotential edge rt rootSite hpath δ hzero
  have hδr(k:r):δ (rootSite k)=0:=by
    have h:=actualWindowGaugeTreeLift_root rt path v f rootSite k (hroot k).1 (hroot k).2
    change φ (rootSite k)-ψ (rootSite k)=0
    rw [show ψ (rootSite k)=f k from h]
    simp [f]
  have hφψ:φ=ψ:=by
    funext x
    have hx:=congrFun hδ x
    rw [hδr] at hx
    exact sub_eq_zero.mp hx
  have hφ:φ=P.mulVec c+F.mulVec f:=by
    rw [hP,hF,hc,hφψ]
    funext x
    exact actualWindowGaugeTreeLift_split rt path v f x
  refine ⟨(c,f),?_⟩
  apply hJ
  simp only [Matrix.mulVec_add,Matrix.mulVec_mulVec,hJV,hJG,Matrix.add_mulVec]
  rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,add_assoc,←Matrix.mulVec_add,←hφ,hc]
  exact hdec
#print axioms actualWindowGaugeTreeChartOnto
end
end XuGap
