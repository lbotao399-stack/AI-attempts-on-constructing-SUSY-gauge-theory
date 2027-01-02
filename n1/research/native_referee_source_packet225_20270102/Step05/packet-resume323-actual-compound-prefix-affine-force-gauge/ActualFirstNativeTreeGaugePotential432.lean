import ActualFirstNativeHardQ1Ultra432

/-! Exact actual chosen forest linear gauge potential from its own
ordered native signed routes. The actual generated prefix certificate
makes A−grad φ vanish on every stored tree link; true fixed roots have
φ=0. No chosen global affine or toron projection. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeAdditiveAxialCurl851
open XuGap.ActualNativeGroupedPathPrice851
noncomputable section
variable {n:ℕ}[NeZero n]

def actualFirstNativeTreeLinearGaugePotential432(F:ActualAuxiliaryForestPaths n)(A:Cochain n)(x:Site n):ℝ:=
  sumSigned A (F.root x) (F.route x)

def ActualFirstNativeTreePrefix432(F:ActualAuxiliaryForestPaths n):Prop:=
  ∀x:Site n,∀e:Link n,e∈actualRouteReads (F.root x) (F.route x)→
    F.root e.1=F.root (advance e.1 e.2) ∧
      (F.route (advance e.1 e.2)=F.route e.1++[.inl e.2] ∨
       F.route e.1=F.route (advance e.1 e.2)++[.inr e.2])

theorem actualFirstNativeTreeLinearGaugeRoot432(F:ActualAuxiliaryForestPaths n)(A:Cochain n)
    (x:Site n)(hx:F.root x=x):actualFirstNativeTreeLinearGaugePotential432 F A x=0:=by
  simp [actualFirstNativeTreeLinearGaugePotential432,F.rootPath x hx,sumSigned]

theorem actualFirstNativeTreeLinearGaugeFix432(F:ActualAuxiliaryForestPaths n)
    (hPrefix:ActualFirstNativeTreePrefix432 F)(A:Cochain n)
    (x:Site n)(e:Link n)(he:e∈actualRouteReads (F.root x) (F.route x)):
    (A-gradient (actualFirstNativeTreeLinearGaugePotential432 F A)) e=0:=by
  rcases hPrefix x e he with ⟨hroot,hpath|hpath⟩
  · change A e-(actualFirstNativeTreeLinearGaugePotential432 F A (advance e.1 e.2)-
      actualFirstNativeTreeLinearGaugePotential432 F A e.1)=0
    unfold actualFirstNativeTreeLinearGaugePotential432
    rw [←hroot,hpath,sumSigned_append,F.endpoint]
    simp [sumSigned,stepVal] <;> ring
  · change A e-(actualFirstNativeTreeLinearGaugePotential432 F A (advance e.1 e.2)-
      actualFirstNativeTreeLinearGaugePotential432 F A e.1)=0
    unfold actualFirstNativeTreeLinearGaugePotential432
    rw [hroot,hpath,sumSigned_append,F.endpoint]
    simp [sumSigned,stepVal,retreat_advance] <;> ring

theorem actualFirstNativeTreeLinearGaugeCurl432(F:ActualAuxiliaryForestPaths n)(A:Cochain n)
    (x:Site n)(i j:Fin 4):
    curl (A-gradient (actualFirstNativeTreeLinearGaugePotential432 F A)) x i j=curl A x i j:=by
  let φ:=actualFirstNativeTreeLinearGaugePotential432 F A
  unfold curl gradient
  simp only [Pi.sub_apply]
  rw [advance_comm]
  ring

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstNativeTreeLinearGaugeFix432
#print axioms Step17Source.Occupied.Marked.actualFirstNativeTreeLinearGaugeCurl432
