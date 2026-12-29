import XuGap.ActualStationaryBranchQueries948

/-! Turn exact query dependence into an actual retained-input function
by evaluating the original map on one fixed completion. This is only
a representative of the original read; no new coefficient is fitted. -/
noncomputable section
namespace XuGap.ActualStationaryTagRestriction944
open XuGap.ActualStationaryBranchQueries948
variable {K V W:Type*}

def extendRetained (p:K→Prop) [DecidablePred p] (v₀:V)
    (i:{k:K//p k}→V) : K→V :=
  fun k=>if h:p k then i ⟨k,h⟩ else v₀

def restrictRead (p:K→Prop) [DecidablePred p] (v₀:V)
    (f:(K→V)→W) (i:{k:K//p k}→V):W:=
  f (extendRetained p v₀ i)

theorem restrictRead_same (p:K→Prop) [DecidablePred p] (v₀:V)
    (f:(K→V)→W)
    (h:∀ i j,(∀ k,p k→i k=j k)→f i=f j)
    (i:K→V):
    f i=restrictRead p v₀ f (fun k=>i k):=by
  apply h
  intro k hk
  simp [extendRetained,hk]

theorem restrictRead_from_queries [DecidableEq K] (p:K→Prop) [DecidablePred p]
    (v₀:V) (R:Finset K) (f:(K→V)→W)
    (hR:∀ k∈R,p k) (hf:Reads R f) (i:K→V):
    f i=restrictRead p v₀ f (fun k=>i k):=
  restrictRead_same p v₀ f
    (fun i j hh=>hf i j (fun k hk=>hh k (hR k hk))) i

end XuGap.ActualStationaryTagRestriction944
end
#print axioms XuGap.ActualStationaryTagRestriction944.restrictRead_same
#print axioms XuGap.ActualStationaryTagRestriction944.restrictRead_from_queries

