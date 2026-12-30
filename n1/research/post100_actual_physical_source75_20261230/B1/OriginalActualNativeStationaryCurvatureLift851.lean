import OriginalActualNativeAxialWitnessGenerator851

set_option maxRecDepth 8000
set_option maxHeartbeats 600000
namespace XuGap.ActualNativeStationaryCurvatureLift851
open ActualFiniteSU2OverlapU01 ActualNativeAdditiveAxialCurl851 ActualNativeSignedRootedPredictor851
  ActualNativeLocalGapRow851 ActualNativeFlatPatchGap851 ActualNativeAxialWitnessGenerator851
open scoped BigOperators
variable {n : ℕ} [NeZero n]

/-- Before the original j-run in the actual four-axis path. -/
def axisBefore (x : Fin 4→ℕ) (j : Fin 4) : List (Fin 4) :=
  if j=0 then [] else if j=1 then List.replicate (x 0) 0
  else if j=2 then List.replicate (x 0) 0 ++ List.replicate (x 1) 1
  else List.replicate (x 0) 0 ++ List.replicate (x 1) 1 ++ List.replicate (x 2) 2

theorem preRun (x : Fin 4→ℕ) (j : Fin 4) :
    axisPre x j=axisBefore x j++List.replicate (x j) j := by
  fin_cases j <;> simp [axisPre,axisBefore,fourAxis,List.append_assoc]

theorem endFullRun (x : Site n) (j : Fin 4) :
    pathEnd x (List.replicate n j)=x := by
  fin_cases j <;> simp [endRun0,endRun1,endRun2,endRun3]

theorem offsetWrap (b x : Fin n) (hn:1<n) (h:(x-b).val+1=n) :
    (x+1-b).val=0 := by
  rw [add_sub_right_comm, Fin.val_add,Fin.val_one' n,Nat.mod_eq_of_lt hn,h,Nat.mod_self]

theorem offsetsWrap (base x : Site n) (j : Fin 4) (hn:1<n)
    (h:offsets base x j+1=n) (i : Fin 4) :
    offsets base (advance x j) i=if i=j then 0 else offsets base x i := by
  fin_cases j <;> fin_cases i <;> simp [offsets,advance] at h ⊢
  all_goals exact Fin.ext (offsetWrap _ _ hn h)

theorem axialWrap (x:Fin 4→ℕ) (j:Fin 4) :
    axisBefore x j++axisTail x j =
    fourAxis (if (0:Fin 4)=j then 0 else x 0)
      (if (1:Fin 4)=j then 0 else x 1)
      (if (2:Fin 4)=j then 0 else x 2)
      (if (3:Fin 4)=j then 0 else x 3) := by
  fin_cases j <;> simp [axisBefore,axisTail,fourAxis,List.append_assoc]

/-- Actual winding coordinate on the one relevant base-offset wrap
edge: the FULL positive period path at its original prefix anchor.
No assertion that this winding transporter is the identity. -/
def windingVal (a : Cochain n) (base : Site n) (e : Link n) : ℝ :=
  if offsets base e.1 e.2+1=n then
    pathSum a (pathEnd base (axisBefore (offsets base e.1) e.2)) (List.replicate n e.2)
  else 0

/-- Literal finite native curvature/winding row for the chosen axial lift:
each ordinary curl is a true native elementary signed plaquette read. -/
def curvatureLift (a : Cochain n) (base : Site n) (e : Link n) : ℝ :=
  -pathCurl a (pathEnd base (axisPre (offsets base e.1) e.2)) e.2
      (axisTail (offsets base e.1) e.2)+windingVal a base e

theorem axialResidualLift (a : Cochain n) (base : Site n) (hn:1<n) (e : Link n) :
    subC a (gradient (axialPotential a base)) e=curvatureLift a base e := by
  let x:=offsets base e.1
  have hA:=axialRow a base e.2 (axisPre x e.2) (axisTail x e.2)
  have hh:=axialSplit x e.2
  have he : pathEnd base (axisPre x e.2++axisTail x e.2)=e.1 := by
    rw [hh]; exact endAxial base e.1
  have hu : pathSum a base (axisPre x e.2++axisTail x e.2)=axialPotential a base e.1 := by
    rw [hh]; rfl
  rw [he,hu] at hA
  by_cases hwrap:x e.2+1=n
  · have hins : axisPre x e.2++e.2::axisTail x e.2 =
        axisBefore x e.2++List.replicate n e.2++axisTail x e.2 := by
      rw [preRun,List.append_assoc]
      have hrep : List.replicate (x e.2) e.2++[e.2]=List.replicate n e.2 := by
        calc
          _ = List.replicate (x e.2+1) e.2 := by rw [List.replicate_succ']
          _ = _ := congrArg (fun k=> List.replicate k e.2) hwrap
      rw [← hrep]
      simp [List.append_assoc]
    have hend : pathSum a base (axisBefore x e.2++axisTail x e.2) =
        axialPotential a base (advance e.1 e.2) := by
      rw [axialWrap]
      unfold axialPotential
      simp_rw [offsetsWrap base e.1 e.2 hn hwrap]
      rfl
    have hintegral : pathSum a base (axisPre x e.2++e.2::axisTail x e.2) =
        axialPotential a base (advance e.1 e.2) +
        pathSum a (pathEnd base (axisBefore x e.2)) (List.replicate n e.2) := by
      rw [hins,← hend]
      simp only [pathSum_append,pathEnd_append,endFullRun]
      ring
    rw [hintegral] at hA
    change x e.2+1=n at hwrap
    unfold curvatureLift windingVal
    change subC a (gradient (axialPotential a base)) e =
      -pathCurl a (pathEnd base (axisPre x e.2)) e.2 (axisTail x e.2) +
        (if x e.2+1=n then pathSum a (pathEnd base (axisBefore x e.2)) (List.replicate n e.2) else 0)
    rw [if_pos hwrap]
    simp only [subC,gradient]
    linarith
  · have hhV (i:Fin 4) : x i<n := by
      fin_cases i <;> exact Fin.isLt _
    have hv : x e.2<n := hhV e.2
    have hlt:x e.2+1<n := by omega
    have hintegral : pathSum a base (axisPre x e.2++e.2::axisTail x e.2) =
        axialPotential a base (advance e.1 e.2) := by
      rw [axialInsert]
      unfold axialPotential
      simp_rw [offsets_advance base e.1 e.2 hn hlt]
      rfl
    rw [hintegral] at hA
    unfold curvatureLift windingVal
    change subC a (gradient (axialPotential a base)) e =
      -pathCurl a (pathEnd base (axisPre x e.2)) e.2 (axisTail x e.2) +
        (if x e.2+1=n then pathSum a (pathEnd base (axisBefore x e.2)) (List.replicate n e.2) else 0)
    rw [if_neg hwrap,add_zero]
    exact hA

/-- Stationary degree-one numerical Taylor row, componentwise real.
Complex spin matrix entries use independent real and imaginary rows. -/
def linearRow (R : Finset (Link n)) (c : Link n→ℝ) (a : Cochain n) : ℝ :=
  ∑ e∈R,c e*a e

/-- Actual two-slot ordered numerical Taylor coefficient.
No diagonal/commuting assumption on the two coefficient indices. -/
def bilinearRow (R S : Finset (Link n)) (c : Link n→Link n→ℝ)
    (a b : Cochain n) : ℝ :=
  ∑ e∈R,∑ f∈S,c e f*a e*b f

omit [NeZero n] in
theorem linearRow_sub (R : Finset (Link n)) (c : Link n→ℝ) (a b : Cochain n) :
    linearRow R c (subC a b)=linearRow R c a-linearRow R c b := by
  unfold linearRow subC
  simp_rw [mul_sub,Finset.sum_sub_distrib]

omit [NeZero n] in
theorem bilinearRow_sub_left (R S : Finset (Link n)) (c : Link n→Link n→ℝ)
    (a b v : Cochain n) :
    bilinearRow R S c (subC a b) v =
      bilinearRow R S c a v-bilinearRow R S c b v := by
  unfold bilinearRow subC
  simp_rw [mul_sub,sub_mul,Finset.sum_sub_distrib]

omit [NeZero n] in
theorem bilinearRow_sub_right (R S : Finset (Link n)) (c : Link n→Link n→ℝ)
    (v a b : Cochain n) :
    bilinearRow R S c v (subC a b) =
      bilinearRow R S c v a-bilinearRow R S c v b := by
  unfold bilinearRow subC
  simp_rw [mul_sub,Finset.sum_sub_distrib]

/-- Actual numerical degree-one Ward-null coefficient factors through
the generated literal native curvature plus winding slots. -/
theorem stationaryLinearLift (R : Finset (Link n)) (c : Link n→ℝ)
    (a : Cochain n) (base : Site n) (hn:1<n)
    (hWard:∀ u:Site n→ℝ,linearRow R c (gradient u)=0) :
    linearRow R c a=linearRow R c (curvatureLift a base) := by
  have he : subC a (gradient (axialPotential a base))=curvatureLift a base := by
    funext e
    exact axialResidualLift a base hn e
  rw [← he,linearRow_sub,hWard,sub_zero]

/-- Actual degree-two Taylor row with separately vanishing gradient
arguments, as in original Stationary §3. Both true argument curvature
lifts are generated; same exact row values, including winding. -/
theorem stationaryBilinearLift (R S : Finset (Link n)) (c : Link n→Link n→ℝ)
    (a b : Cochain n) (base : Site n) (hn:1<n)
    (hWardL:∀ (u:Site n→ℝ) v,bilinearRow R S c (gradient u) v=0)
    (hWardR:∀ (u:Site n→ℝ) v,bilinearRow R S c v (gradient u)=0) :
    bilinearRow R S c a b=bilinearRow R S c (curvatureLift a base) (curvatureLift b base) := by
  have he (v : Cochain n) : subC v (gradient (axialPotential v base))=curvatureLift v base := by
    funext e
    exact axialResidualLift v base hn e
  rw [← he a,← he b,bilinearRow_sub_left,hWardL,sub_zero,bilinearRow_sub_right,hWardR,sub_zero]

end XuGap.ActualNativeStationaryCurvatureLift851
#print axioms XuGap.ActualNativeStationaryCurvatureLift851.preRun
#print axioms XuGap.ActualNativeStationaryCurvatureLift851.endFullRun
#print axioms XuGap.ActualNativeStationaryCurvatureLift851.offsetWrap
#print axioms XuGap.ActualNativeStationaryCurvatureLift851.offsetsWrap
#print axioms XuGap.ActualNativeStationaryCurvatureLift851.axialWrap
#print axioms XuGap.ActualNativeStationaryCurvatureLift851.axialResidualLift
#print axioms XuGap.ActualNativeStationaryCurvatureLift851.stationaryLinearLift
#print axioms XuGap.ActualNativeStationaryCurvatureLift851.stationaryBilinearLift
