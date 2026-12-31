import OriginalActualNativeFaceSelectorBall851
import Mathlib.Tactic.Linarith

/-! Native signed torus triangle and original H2-to-H5 owner join.
Distance uses actual lifts, not a new abstract metric. The actual
typed seed incidence and mandatory large partition imply the supplied
same-component join closure. -/
namespace XuGap.ActualNativeH2OwnerJoin851
open ActualNativeFaceSelectorBall851
noncomputable section
variable {n:ℕ} [NeZero n]

theorem nativeSupTriangle (x y z:Site n):
    nativeSupDist x z≤nativeSupDist x y+nativeSupDist y z:=by
  classical
  obtain ⟨r,hr,hR⟩:=nativeSupSpec x y
  obtain ⟨s,hs,hS⟩:=nativeSupSpec y z
  have hRZ:torusShift x (fun i=>r i+s i)=z:=by
    funext i
    have hx:=congrFun hr i
    have hy:=congrFun hs i
    simp only [torusShift] at hx hy ⊢
    rw [Int.cast_add,←add_assoc,hx,hy]
  have hB:∀ i:Fin 4,|r i+s i|≤((nativeSupDist x y+nativeSupDist y z:ℕ):ℤ):=by
    intro i
    calc
      _ ≤ |r i|+|s i|:=abs_add_le _ _
      _ ≤ _:=by exact_mod_cast add_le_add (hR i) (hS i)
  exact Nat.find_min' (existsRadius x z) ⟨fun i=>r i+s i,hRZ,hB⟩

theorem actualNearOwnerJoin (s p q:Site n)(r c:ℝ)(_hr:0<r)(_hc:0≤c)
    (hsp:(nativeSupDist s p:ℝ)≤2*r+c)
    (hpq:(nativeSupDist p q:ℝ)≤r/50+c)
    (hcsmall:2*c≤r):
    (nativeSupDist s q:ℝ)≤20*r:=by
  have hh:(nativeSupDist s q:ℝ)≤(nativeSupDist s p:ℝ)+(nativeSupDist p q:ℝ):=by
    exact_mod_cast nativeSupTriangle s p q
  linarith only [hh,hsp,hpq,hcsmall,_hr]

theorem actualOwnerMembership {Seed:Type}(site:Seed→Site n)(owner:Seed→Prop)
    (s q:Seed)(p:Site n)(r c:ℝ)(_hr:0<r)(_hc:0≤c)(hs:owner s)
    (hsp:(nativeSupDist (site s) p:ℝ)≤2*r+c)
    (hpq:(nativeSupDist p (site q):ℝ)≤r/50+c)
    (hcsmall:2*c≤r)
    (hjoin:∀ a b:Seed,owner a → (nativeSupDist (site a) (site b):ℝ)≤20*r → owner b):
    owner q:=
  hjoin s q hs (actualNearOwnerJoin (site s) p (site q) r c _hr _hc hsp hpq hcsmall)
end
end XuGap.ActualNativeH2OwnerJoin851
#print axioms XuGap.ActualNativeH2OwnerJoin851.nativeSupTriangle
#print axioms XuGap.ActualNativeH2OwnerJoin851.actualNearOwnerJoin
#print axioms XuGap.ActualNativeH2OwnerJoin851.actualOwnerMembership
