import OriginalActualNativeSignedRootedPredictor851

set_option maxRecDepth 8000
set_option maxHeartbeats 500000
namespace XuGap.ActualNativeLocalGapRow851
open ActualFiniteSU2OverlapU01 ActualNativeAdditiveAxialCurl851 ActualNativeSignedRootedPredictor851
open scoped BigOperators
variable {n : ℕ} [NeZero n]

def subC (a b : Cochain n) : Cochain n := fun e => a e-b e

theorem step_sub (a b : Cochain n) (x : Site n) (s : Step) :
    stepVal (subC a b) x s=stepVal a x s-stepVal b x s := by
  rcases s with j|j
  · simp [stepVal,subC]
  · simp only [stepVal,subC]; ring

theorem signed_sub (a b : Cochain n) (x : Site n) (p : List Step) :
    sumSigned (subC a b) x p=sumSigned a x p-sumSigned b x p := by
  induction p generalizing x with
  | nil => simp [sumSigned]
  | cons s p ih =>
    simp only [sumSigned,step_sub,ih]
    ring

theorem frame_sub {S J : Type} [Fintype S] [Fintype J]
    (site : S→Site n) (path : S→S→J→List Step) (w : J→ℝ)
    (a b : Cochain n) (x : S) :
    frameResponse site path w (subC a b) x =
      frameResponse site path w a x-frameResponse site path w b x := by
  unfold frameResponse
  simp_rw [signed_sub,mul_sub,Finset.sum_sub_distrib]
  rw [← sub_div]
  ring

theorem bond_sub {S T J K I : Type} [Fintype S] [Fintype T]
    [Fintype J] [Fintype K] [Fintype I]
    (site : S → Site n) (site' : T → Site n)
    (path : S → S → J → List Step) (path' : T → T → K → List Step)
    (w : J→ℝ) (w' : K→ℝ) (root : S) (root' : T)
    (left : I→S) (right : I→T) (conn : I→List Step) (weight : I→ℝ)
    (a b : Cochain n) :
    rootedBond site site' path path' w w' root root' left right conn weight (subC a b) =
      rootedBond site site' path path' w w' root root' left right conn weight a -
      rootedBond site site' path path' w w' root root' left right conn weight b := by
  unfold rootedBond
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [frame_sub,signed_sub]
  ring

/-- The actual tree path from the root to e and the actual return path
to the next root both have zero integral on the physical tree slice. -/
theorem treePathValue (a : Cochain n) (r : Site n) (e : Link n) (p q : List Step)
    (hp : endSigned r p=e.1) (ha : sumSigned a r p=0)
    (hb : sumSigned a (advance e.1 e.2) q=0) :
    sumSigned a r (p++Sum.inl e.2::q)=a e := by
  rw [sumSigned_append,hp,ha]
  simp only [sumSigned,stepVal,stepEnd,hb,add_zero,zero_add]

theorem treePathEnd (r r' : Site n) (e : Link n) (p q : List Step)
    (hp : endSigned r p=e.1) (hq : endSigned (advance e.1 e.2) q=r') :
    endSigned r (p++Sum.inl e.2::q)=r' := by
  rw [endSigned_append,hp]
  exact hq

/-- Exact interior tree-slice residual, preserving actual tree support. -/
theorem insideTreeResidual (a : Cochain n) (u : Site n→ℝ) (r : Site n)
    (e : Link n) (p q : List Step)
    (hp : endSigned r p=e.1) (hq : endSigned (advance e.1 e.2) q=r)
    (ha : sumSigned a r p=0) (hb : sumSigned a (advance e.1 e.2) q=0) :
    a e=sumSigned (subC a (gradient u)) r (p++Sum.inl e.2::q) := by
  rw [signed_sub,treePathValue a r e p q hp ha hb,signed_gradient,
    treePathEnd r r e p q hp hq,sub_self,sub_zero]

/-- Literal crossing-link version of (8.37), BEFORE taking a norm.
The Q_r row is the actual finite pair/connector mean formula, not an
arbitrary matrix having a desired local-gap property. -/
theorem crossingTreeResidual {S T J K I : Type}
    [Fintype S] [Nonempty S] [Fintype T] [Nonempty T]
    [Fintype J] [Fintype K] [Fintype I]
    (site : S → Site n) (site' : T → Site n)
    (path : S → S → J → List Step) (path' : T → T → K → List Step)
    (w : J→ℝ) (w' : K→ℝ) (hw : ∑ o,w o=1) (hw' : ∑ o,w' o=1)
    (he : ∀ x y o,endSigned (site x) (path x y o)=site y)
    (he' : ∀ x y o,endSigned (site' x) (path' x y o)=site' y)
    (root : S) (root' : T) (left : I→S) (right : I→T)
    (conn : I→List Step) (weight : I→ℝ) (hweight : ∑ i,weight i=1)
    (hc : ∀ i,endSigned (site (left i)) (conn i)=site' (right i))
    (a : Cochain n) (u : Site n→ℝ) (e : Link n) (p q : List Step)
    (hp : endSigned (site root) p=e.1)
    (hq : endSigned (advance e.1 e.2) q=site' root')
    (ha : sumSigned a (site root) p=0) (hb : sumSigned a (advance e.1 e.2) q=0) :
    a e = rootedBond site site' path path' w w' root root' left right conn weight a
     + sumSigned (subC a (gradient u)) (site root) (p++Sum.inl e.2::q)
     - rootedBond site site' path path' w w' root root' left right conn weight (subC a (gradient u)) := by
  rw [bond_sub,signed_sub,treePathValue a (site root) e p q hp ha hb,signed_gradient,
    treePathEnd (site root) (site' root') e p q hp hq,
    rootedBondGradient site site' path path' w w' hw hw' he he'
      root root' left right conn weight hweight hc u]
  ring

/-- Actual stored positive coordinate read by a signed step. -/
def stepRead (x : Site n) : Step → Link n
  | .inl j => (x,j)
  | .inr j => (retreat x j,j)

def pathReads (x : Site n) : List Step → List (Link n)
  | [] => []
  | s::p => stepRead x s::pathReads (stepEnd x s) p

theorem step_abs_read (a : Cochain n) (x : Site n) (s : Step) :
    |stepVal a x s|=|a (stepRead x s)| := by
  rcases s with j|j <;> simp [stepRead,stepVal]

/-- Local actual path bound from the complete list of read coordinates,
not a global uniform cochain bound. -/
theorem pathSum_abs_bound (a : Cochain n) (x : Site n) (p : List Step) (m : ℝ)
    (h : ∀ e∈pathReads x p, |a e|≤m) :
    |sumSigned a x p| ≤ (p.length:ℝ)*m := by
  induction p generalizing x with
  | nil => simp [sumSigned]
  | cons s p ih =>
    have hh := h (stepRead x s) (by simp [pathReads])
    have ht := ih (stepEnd x s) (fun e he => h e (by simp [pathReads,he]))
    simp only [sumSigned,List.length_cons,Nat.cast_add,Nat.cast_one]
    calc
      _ ≤ |stepVal a x s|+|sumSigned a (stepEnd x s) p| := abs_add_le _ _
      _ ≤ m+(p.length:ℝ)*m := add_le_add (by rwa [step_abs_read]) ht
      _ = _ := by ring

abbrev CurlRead (n : ℕ) := Site n × Fin 4 × Fin 4

def curlReads (x : Site n) (j : Fin 4) : List (Fin 4) → List (CurlRead n)
  | [] => []
  | i::p => (x,j,i)::curlReads (advance x i) j p

theorem pathCurl_abs_bound (a : Cochain n) (x : Site n) (j : Fin 4) (p : List (Fin 4))
    (m : ℝ) (h : ∀ e∈curlReads x j p, |curl a e.1 e.2.1 e.2.2|≤m) :
    |pathCurl a x j p|≤(p.length:ℝ)*m := by
  induction p generalizing x with
  | nil => simp [pathCurl]
  | cons i p ih =>
    have hh := h (x,j,i) (by simp [curlReads])
    have ht := ih (advance x i) (fun e he => h e (by simp [curlReads,he]))
    simp only [pathCurl,List.length_cons,Nat.cast_add,Nat.cast_one]
    calc
      _ ≤ |curl a x j i|+|pathCurl a (advance x i) j p| := abs_add_le _ _
      _ ≤ m+(p.length:ℝ)*m := add_le_add hh ht
      _ = _ := by ring

/-- Strict local axial residual bound on the true lifted path read.
The two u identities are supplied by the actual local lower-corner
axial potential on the patch; the support of curlReads is literal. -/
theorem axialResidual_abs_bound (a : Cochain n) (u : Site n→ℝ) (o : Site n)
    (e : Link n) (pre tail : List (Fin 4)) (m : ℝ)
    (he : pathEnd o (pre++tail)=e.1)
    (hu0 : u e.1=pathSum a o (pre++tail))
    (hu1 : u (advance e.1 e.2)=pathSum a o (pre++e.2::tail))
    (hc : ∀ f∈curlReads (pathEnd o pre) e.2 tail,|curl a f.1 f.2.1 f.2.2|≤m) :
    |subC a (gradient u) e|≤(tail.length:ℝ)*m := by
  have h := axialRow a o e.2 pre tail
  rw [he,← hu1,← hu0] at h
  change a e - (u (advance e.1 e.2)-u e.1) = -pathCurl a (pathEnd o pre) e.2 tail at h
  change |a e-(u (advance e.1 e.2)-u e.1)|≤_
  rw [h,abs_neg]
  exact pathCurl_abs_bound a (pathEnd o pre) e.2 tail m hc

end XuGap.ActualNativeLocalGapRow851
#print axioms XuGap.ActualNativeLocalGapRow851.step_sub
#print axioms XuGap.ActualNativeLocalGapRow851.signed_sub
#print axioms XuGap.ActualNativeLocalGapRow851.frame_sub
#print axioms XuGap.ActualNativeLocalGapRow851.bond_sub
#print axioms XuGap.ActualNativeLocalGapRow851.treePathValue
#print axioms XuGap.ActualNativeLocalGapRow851.treePathEnd
#print axioms XuGap.ActualNativeLocalGapRow851.insideTreeResidual
#print axioms XuGap.ActualNativeLocalGapRow851.crossingTreeResidual
#print axioms XuGap.ActualNativeLocalGapRow851.step_abs_read
#print axioms XuGap.ActualNativeLocalGapRow851.pathSum_abs_bound
#print axioms XuGap.ActualNativeLocalGapRow851.pathCurl_abs_bound
#print axioms XuGap.ActualNativeLocalGapRow851.axialResidual_abs_bound
