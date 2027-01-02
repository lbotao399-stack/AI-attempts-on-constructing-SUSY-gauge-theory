import ActualNativePhysicalPathReach432
import ActualOldNativePhysicalPrimitiveEndpoints432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeFaceSelectorBall851
open scoped Matrix
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}
def actualNativePhysicalCompAnchor432(f:(ActualOldNativeSpinSite432 n)→NativeSite m)(g:(ActualOldNativeSpinSite432 m)→NativeSite m):(ActualOldNativeSpinCompression432 n m)→NativeSite m:=
  Sum.elim (fun i=>f i.val) (fun j=>g j.val)
def actualNativePhysicalAFReach432{S:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 m) Read}
    {f:ActualOldNativeSpinSite432 n→NativeSite m}{g:ActualOldNativeSpinSite432 m→NativeSite m}
    {s:Read→NativeSite m}{a:ℝ}
    (u:ActualNativePhysicalPathReach432 S f g s a)(z:ℂ):
    ActualNativePhysicalPathReach432 (actualOldNativeColorAF432 S z) (actualNativePhysicalCompAnchor432 f g) f s a where
  len i j p:=match i with
    | .inl _=>0
    | .inr q=>u.len j q.val p
  weight i j p:=by cases i with
    | inl i=> simp [actualOldNativeColorAF432]
    | inr q=>exact u.weight j q.val p
  endpoints i j p hp:=by cases i with
    | inl i=>
      exact (ActualNativePhysicalPathReach432.one f s a).endpoints i.val j p hp
    | inr q=> exact (u.adj.scale (Complex.exp (z/2))).endpoints q.val j p hp
  left i j p hp e he:=by cases i with
    | inl i=>simp [actualOldNativeColorAF432] at he
    | inr q=>exact (u.adj.scale (Complex.exp (z/2))).left q.val j p hp e he
  right i j p hp e he:=by cases i with
    | inl i=>simp [actualOldNativeColorAF432] at he
    | inr q=>exact (u.adj.scale (Complex.exp (z/2))).right q.val j p hp e he
def actualNativePhysicalAGReach432{S:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 m) Read}
    {f:ActualOldNativeSpinSite432 n→NativeSite m}{g:ActualOldNativeSpinSite432 m→NativeSite m}
    {s:Read→NativeSite m}{a:ℝ}
    (u:ActualNativePhysicalPathReach432 S f g s a)(z:ℂ):
    ActualNativePhysicalPathReach432 (actualOldNativeColorAG432 S z) (actualNativePhysicalCompAnchor432 f g) g s a where
  len i j p:=match i with
    | .inl q=>u.len q.val j p
    | .inr _=>0
  weight i j p:=by cases i with
    | inl q=> exact u.weight q.val j p
    | inr q=>simp [actualOldNativeColorAG432]
  endpoints i j p hp:=by cases i with
    | inl q=>exact (u.scale (Complex.exp (z/2))).endpoints q.val j p hp
    | inr q=> exact (ActualNativePhysicalPathReach432.one g s a).endpoints q.val j p hp
  left i j p hp e he:=by cases i with
    | inl q=>exact (u.scale (Complex.exp (z/2))).left q.val j p hp e he
    | inr q=>simp [actualOldNativeColorAG432] at he
  right i j p hp e he:=by cases i with
    | inl q=>exact (u.scale (Complex.exp (z/2))).right q.val j p hp e he
    | inr q=>simp [actualOldNativeColorAG432] at he
local instance : DecidableEq (ActualOldNativeSpinCompression432 n m) := Classical.decEq _
def actualNativePhysicalGramReach432{S:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 m) Read}
    {P B:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 n) Read}{H:ActualCountableColorPath (ActualOldNativeSpinSite432 m) (ActualOldNativeSpinSite432 m) Read}
    {f:ActualOldNativeSpinSite432 n→NativeSite m}{g:ActualOldNativeSpinSite432 m→NativeSite m}
    {s:Read→NativeSite m}{a:ℝ}
    (u:ActualNativePhysicalPathReach432 S f g s a)(p:ActualNativePhysicalPathReach432 P f f s a)
    (b:ActualNativePhysicalPathReach432 B f f s a)(h:ActualNativePhysicalPathReach432 H g g s a)(z:ℂ):
    ActualNativePhysicalPathReach432 (actualOldNativeColorGram432 S P B H z)
      (actualNativePhysicalCompAnchor432 f g) (actualNativePhysicalCompAnchor432 f g) s a:=
  let RF:=(actualNativePhysicalAFReach432 u z).mul b
  let RFs:=((actualNativePhysicalAFReach432 u (star z)).mul b).adj
  let RG:=actualNativePhysicalAGReach432 u z
  let RGs:=(actualNativePhysicalAGReach432 u (star z)).adj
  let Hc:=(ActualNativePhysicalPathReach432.one g s a).add (h.scale (-1))
  ((RF.mul p).mul RFs).add ((RG.mul Hc).mul RGs)

def actualNativePhysicalCompressionProductReach432{S:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 m) Read}
    {P B:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 n) Read}{H:ActualCountableColorPath (ActualOldNativeSpinSite432 m) (ActualOldNativeSpinSite432 m) Read}
    {A:ActualCountableColorPath (ActualOldNativeSpinCompression432 n m) (ActualOldNativeSpinCompression432 n m) Read}
    {f:ActualOldNativeSpinSite432 n→NativeSite m}{g:ActualOldNativeSpinSite432 m→NativeSite m}
    {s:Read→NativeSite m}{a:ℝ}
    (u:ActualNativePhysicalPathReach432 S f g s a)(p:ActualNativePhysicalPathReach432 P f f s a)
    (b:ActualNativePhysicalPathReach432 B f f s a)(h:ActualNativePhysicalPathReach432 H g g s a)
    (v:ActualNativePhysicalPathReach432 A (actualNativePhysicalCompAnchor432 f g) (actualNativePhysicalCompAnchor432 f g) s a)
    (z ζ:ℂ):
    ActualNativePhysicalPathReach432 (actualOldNativeCompressionProduct432 S P B H z ζ A)
      (actualNativePhysicalCompAnchor432 f g) (actualNativePhysicalCompAnchor432 f g) s a:=
  ((actualNativePhysicalGramReach432 u p b h z).add
    ((ActualNativePhysicalPathReach432.one (actualNativePhysicalCompAnchor432 f g) s a).scale (-ζ))).mul v
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualNativePhysicalCompressionProductReach432
