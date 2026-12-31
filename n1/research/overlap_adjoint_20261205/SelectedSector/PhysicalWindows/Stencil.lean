import PhysicalWindows.Inside

/-! Exact alternative in (8.37). The constructor fixes the full physical query sets and the scalar rooted predictor before evaluating the increment. -/
namespace XuGap.PhysicalWindows
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualNativeAdditiveAxialCurl851
  ActualNativeSignedRootedPredictor851 ActualNativeLocalGapRow851 ActualNativeFlatPatchGap851
  ActualNativeAxialWitnessGenerator851 ActualNativeGeneratedFlatGap851
open Sprint19 ActualFullGramEnergy851
variable {n : ℕ} [NeZero n] {B Kf Kc Kt : ℕ} {I F : Type}

inductive Stencil (active : Finset (Coordinate n)) (B Kf Kc Kt : ℕ)
    (e : Link n) : Finset (CurlRead n) → (Cochain n → ℝ) → Prop where
  | inside (base root : Site n) (p q : List Step)
      (hp : endSigned root p = e.1) (hq : endSigned (advance e.1 e.2) q = root)
      (ha : off active root p) (hb : off active (advance e.1 e.2) q)
      (ht : (walk e p q).length ≤ Kt)
      (hl : lifted base (insideReads root e p q) B) :
      Stencil active B Kf Kc Kt e (axialPatchCurls base (insideReads root e p q)) (fun _ => 0)
  | crossing {S T J K I : Type} [Fintype S] [Nonempty S] [Fintype T] [Nonempty T]
      [Fintype J] [Fintype K] [Fintype I]
      (site : S → Site n) (site' : T → Site n)
      (path : S → S → J → List Step) (path' : T → T → K → List Step)
      (w : J → ℝ) (w' : K → ℝ) (hw0 : ∀ j, 0 ≤ w j) (hw'0 : ∀ j, 0 ≤ w' j)
      (hw : ∑ j, w j = 1) (hw' : ∑ j, w' j = 1)
      (he : ∀ x y j, endSigned (site x) (path x y j) = site y)
      (he' : ∀ x y j, endSigned (site' x) (path' x y j) = site' y)
      (root : S) (root' : T) (left : I → S) (right : I → T)
      (conn : I → List Step) (weight : I → ℝ) (hweight0 : ∀ i, 0 ≤ weight i)
      (hweight : ∑ i, weight i = 1)
      (hc : ∀ i, endSigned (site (left i)) (conn i) = site' (right i))
      (base : Site n) (p q : List Step)
      (hp : endSigned (site root) p = e.1)
      (hq : endSigned (advance e.1 e.2) q = site' root')
      (ha : off active (site root) p) (hb : off active (advance e.1 e.2) q)
      (hlen : ∀ x y j, (path x y j).length ≤ Kf)
      (hlen' : ∀ x y j, (path' x y j).length ≤ Kf)
      (hclen : ∀ i, (conn i).length ≤ Kc)
      (htlen : (walk e p q).length ≤ Kt)
      (hl : lifted base
        (crossingReads site site' path path' root left conn (walk e p q)) B) :
      Stencil active B Kf Kc Kt e (axialPatchCurls base
        (crossingReads site site' path path' root left conn (walk e p q)))
        (rootedBond site site' path path' w w' root root' left right conn weight)

end
end XuGap.PhysicalWindows
#print axioms XuGap.PhysicalWindows.Stencil
