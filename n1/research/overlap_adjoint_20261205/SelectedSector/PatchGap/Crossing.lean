import PatchGap.Nearby

/-! Generate the exact flat stencil and the curved comparisons for a physical crossing. The root and connector order labels are identical in both proofs. -/
namespace XuGap.PatchGap
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 PhysicalWindows
open scoped Matrix.Norms.Operator
open NormedSpace
variable {n : ℕ}

open ActualNativeAdditiveAxialCurl851 ActualNativeLocalGapRow851
variable [NeZero n]

open ActualNativeSignedRootedPredictor851 ActualNativeGeneratedFlatGap851
variable {S J : Type} [Fintype S] [Fintype J]
variable {T K I : Type} [Fintype T] [Fintype K] [Fintype I]

open Sprint19 ActualNativeAxialWitnessGenerator851
open ActualNativeFaceSelectorBall851 (nativeSupDist)
open ActualStoredFaceSelectorPrice851 (anchor)
open OccupiedCover (distance_add distance_reverse)
variable {H X : Type} [Fintype H] {m : ℕ} {U : Config n} {data : Data H n m}
    {x : Coordinate n} {g : Site n → SU2} {B Kf Kc Kt R : ℕ}
    {a : Label H n m → Coordinate n} {A D t δ : ℝ} {Q : Config n → SU2}
    {p : Predictor n S T J K I}
variable {W : Windows X (Coordinate n)}

theorem crossing (d : SquareData data a U g B R x A D t δ)
    (channel : H) (bond : Link m)
    (factor : noiseFactor data channel ≠ 0) (amount : ((noiseFactor data channel)⁻¹)^2 ≤ A^2)
    (identify : ∀ i z, data.Q channel bond i z = rightRead Q U i z)
    (branch : p.branch U Q) (length : p.Length Kf Kc)
    (inside : price (max Kf Kc)*δ < (p.b.estimate (max Kf Kc)).radius)
    (budget : p.b.cost Kf Kc*δ ≤ D*t)
    (base : ∀ i, near R x (a (noise n channel bond i)))
    (corner : Site n) (h k : List Step)
    (left : endSigned p.start h = x.1.1)
    (right : endSigned (advance x.1.1 x.1.2) k = p.finish)
    (tree : off W.active p.start h) (tree' : off W.active (advance x.1.1 x.1.2) k)
    (len : (walk x.1 h k).length ≤ Kt)
    (hl : lifted corner (p.crossing (walk x.1 h k)) B) :
    Patch W (rows data) a B Kf Kc Kt R A D t x := by
  letI : Nonempty S := ⟨p.b.r⟩
  letI : Nonempty T := ⟨p.b.s⟩
  have s : Stencil W.active B Kf Kc Kt x.1
      (axialPatchCurls corner (p.crossing (walk x.1 h k))) p.flat :=
    .crossing p.l.site p.r.site p.l.route p.r.route p.l.w p.r.w p.l.nn p.r.nn
      p.l.total p.r.total p.l.ends p.r.ends p.b.r p.b.s p.b.left p.b.right p.conn
      p.b.w p.b.nn p.b.total p.ends corner h k left right tree tree' length.left length.right
      length.conn len hl
  have hc : x.1 ∈ p.crossing (walk x.1 h k) :=
    Finset.mem_union_right _ (List.mem_toFinset.mpr (center_walk left k))
  have weak : p.WeakPatch U g Kf Kc δ :=
    ⟨length,d.test.bond hl hc d.radius,d.nn,d.small,inside⟩
  exact ⟨fun e => rot (g e.1),_,_,orthogonal _,s,
    noise_compare W channel bond factor amount identify branch weak budget base hl hc
      ((Nat.le_succ _).trans d.radius),d.compare W s⟩

theorem internal (d : SquareData data a U g B R x A D t δ)
    (corner root : Site n) (h k : List Step)
    (left : endSigned root h = x.1.1)
    (right : endSigned (advance x.1.1 x.1.2) k = root)
    (tree : off W.active root h) (tree' : off W.active (advance x.1.1 x.1.2) k)
    (len : (walk x.1 h k).length ≤ Kt)
    (hl : lifted corner (insideReads root x.1 h k) B) :
    Patch W (rows data) a B Kf Kc Kt R A D t x := by
  have s : Stencil W.active B Kf Kc Kt x.1 (axialPatchCurls corner (insideReads root x.1 h k))
      (fun _ => 0) := .inside corner root h k left right tree tree' len hl
  exact ⟨fun e => rot (g e.1),_,_,orthogonal _,s,zero_compare d.charge,d.compare W s⟩

end
end XuGap.PatchGap
#print axioms XuGap.PatchGap.crossing
#print axioms XuGap.PatchGap.internal
