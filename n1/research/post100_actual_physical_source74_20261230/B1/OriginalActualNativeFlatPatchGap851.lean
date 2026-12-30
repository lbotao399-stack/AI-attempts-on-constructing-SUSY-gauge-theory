import OriginalActualNativeLocalGapRow851

set_option maxRecDepth 8000
set_option maxHeartbeats 500000
namespace XuGap.ActualNativeFlatPatchGap851
open ActualFiniteSU2OverlapU01 ActualNativeAdditiveAxialCurl851
  ActualNativeSignedRootedPredictor851 ActualNativeLocalGapRow851
open scoped BigOperators
variable {n : ℕ} [NeZero n]

/-- Positive normalized original path/sample average. -/
theorem weighted_abs {I : Type} [Fintype I] (w f : I→ℝ) (m : ℝ)
    (hw : ∀ i,0≤w i) (hs : ∑ i,w i=1) (hf : ∀ i,|f i|≤m) :
    |∑ i,w i*f i|≤m := by
  calc
    _ ≤ ∑ i,|w i*f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i,w i*m := Finset.sum_le_sum (fun i _=>by
      rw [abs_mul,abs_of_nonneg (hw i)]
      exact mul_le_mul_of_nonneg_left (hf i) (hw i))
    _ = _ := by rw [← Finset.sum_mul,hs,one_mul]

theorem frame_bound {S J : Type} [Fintype S] [Nonempty S] [Fintype J]
    (site : S→Site n) (path : S→S→J→List Step) (w : J→ℝ)
    (a : Cochain n) (m : ℝ) (hw : ∀ j,0≤w j) (hws : ∑ j,w j=1)
    (hp : ∀ x y j,|sumSigned a (site x) (path x y j)|≤m) (x : S) :
    |frameResponse site path w a x|≤m := by
  have hy (y:S) := weighted_abs w (fun j=>sumSigned a (site x) (path x y j)) m hw hws (hp x y)
  have hc : 0 < (Fintype.card S:ℝ) := by exact_mod_cast Fintype.card_pos
  unfold frameResponse
  rw [abs_div,abs_neg,abs_of_pos hc]
  apply (div_le_iff₀ hc).2
  calc
    _ ≤ ∑ y:S, |∑ j:J,w j*sumSigned a (site x) (path x y j)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _y:S,m := Finset.sum_le_sum (fun y _=>hy y)
    _ = _ := by simp [Finset.sum_const,nsmul_eq_mul,mul_comm]

/-- Physical finite complete read roster, before any numerical value tests. -/
def PathIn (R : Finset (Link n)) (K : ℕ) (x : Site n) (p : List Step) : Prop :=
  p.length≤K ∧ ∀ e∈pathReads x p,e∈R

theorem pathBound (R : Finset (Link n)) (K : ℕ) (a : Cochain n)
    (x : Site n) (p : List Step) (m : ℝ) (hm : 0≤m)
    (hR : ∀ e∈R,|a e|≤m) (hp : PathIn R K x p) :
    |sumSigned a x p|≤(K:ℝ)*m := by
  exact (pathSum_abs_bound a x p m (fun e he=> hR e (hp.2 e he))).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hp.1) hm)

/-- Exact original frame sample average on a true fixed patch.
Every actual pair read is paid by its own supplied support in R. -/
theorem frame_patch_bound {S J : Type} [Fintype S] [Nonempty S] [Fintype J]
    (site : S→Site n) (path : S→S→J→List Step) (w : J→ℝ)
    (R : Finset (Link n)) (K : ℕ) (a : Cochain n) (m : ℝ) (hm : 0≤m)
    (hw : ∀ j,0≤w j) (hws : ∑ j,w j=1) (hR : ∀ e∈R,|a e|≤m)
    (hp : ∀ x y j,PathIn R K (site x) (path x y j)) (x : S) :
    |frameResponse site path w a x|≤(K:ℝ)*m :=
  frame_bound site path w a ((K:ℝ)*m) hw hws
    (fun x y j=>pathBound R K a (site x) (path x y j) m hm hR (hp x y j)) x

/-- Native rooted bond norm from the literal normalized pair-path and
connector reads, all within their genuine physical patch. -/
theorem bond_patch_bound {S T J K I : Type}
    [Fintype S] [Nonempty S] [Fintype T] [Nonempty T]
    [Fintype J] [Fintype K] [Fintype I]
    (site : S→Site n) (site' : T→Site n)
    (path : S→S→J→List Step) (path' : T→T→K→List Step)
    (w : J→ℝ) (w' : K→ℝ) (hw : ∀ j,0≤w j) (hw' : ∀ j,0≤w' j)
    (hws : ∑ j,w j=1) (hws' : ∑ j,w' j=1)
    (root : S) (root' : T) (left : I→S) (right : I→T)
    (conn : I→List Step) (weight : I→ℝ) (hweight0 : ∀ i,0≤weight i)
    (hweight : ∑ i,weight i=1)
    (R : Finset (Link n)) (Kf Kc : ℕ) (a : Cochain n) (m : ℝ) (hm : 0≤m)
    (hR : ∀ e∈R,|a e|≤m)
    (hp : ∀ x y j,PathIn R Kf (site x) (path x y j))
    (hp' : ∀ x y j,PathIn R Kf (site' x) (path' x y j))
    (hc : ∀ i,PathIn R Kc (site (left i)) (conn i)) :
    |rootedBond site site' path path' w w' root root' left right conn weight a|
       ≤ (4*(Kf:ℝ)+(Kc:ℝ))*m := by
  unfold rootedBond
  apply weighted_abs weight _ _ hweight0 hweight
  intro i
  have h1 := abs_le.mp (frame_patch_bound site path w R Kf a m hm hw hws hR hp (left i))
  have h2 := abs_le.mp (frame_patch_bound site path w R Kf a m hm hw hws hR hp root)
  have h3 := abs_le.mp (frame_patch_bound site' path' w' R Kf a m hm hw' hws' hR hp' (right i))
  have h4 := abs_le.mp (frame_patch_bound site' path' w' R Kf a m hm hw' hws' hR hp' root')
  have h5 := abs_le.mp (pathBound R Kc a (site (left i)) (conn i) m hm hR (hc i))
  apply abs_le.mpr
  constructor <;> linarith

/-- Actual lifted axial split witness for a positive link in the local
rectangle, with every true square of its own curl telescope retained. -/
structure AxialWitness (a : Cochain n) (u : Site n→ℝ) (o : Site n) (e : Link n)
    (P : Finset (CurlRead n)) (K : ℕ) where
  pre : List (Fin 4)
  tail : List (Fin 4)
  end_eq : pathEnd o (pre++tail)=e.1
  val_eq : u e.1=pathSum a o (pre++tail)
  next_eq : u (advance e.1 e.2)=pathSum a o (pre++e.2::tail)
  len : tail.length≤K
  reads : ∀ f∈curlReads (pathEnd o pre) e.2 tail,f∈P

noncomputable def curlEnergy (a : Cochain n) (P : Finset (CurlRead n)) : ℝ :=
  ∑ f∈P,(curl a f.1 f.2.1 f.2.2)^2

theorem curlEnergy_nonneg (a : Cochain n) (P : Finset (CurlRead n)) :
    0≤curlEnergy a P := Finset.sum_nonneg (fun _ _=>sq_nonneg _)

theorem curl_sqrt_energy (a : Cochain n) (P : Finset (CurlRead n))
    (f : CurlRead n) (hf : f∈P) :
    |curl a f.1 f.2.1 f.2.2|≤Real.sqrt (curlEnergy a P) := by
  have h : (curl a f.1 f.2.1 f.2.2)^2≤curlEnergy a P := by
    unfold curlEnergy
    exact Finset.single_le_sum (f:=fun g => (curl a g.1 g.2.1 g.2.2)^2) (fun _ _=>sq_nonneg _) hf
  have hs := Real.sq_sqrt (curlEnergy_nonneg a P)
  have ha := sq_abs (curl a f.1 f.2.1 f.2.2)
  nlinarith [abs_nonneg (curl a f.1 f.2.1 f.2.2),Real.sqrt_nonneg (curlEnergy a P)]

/-- Numerical residual bound on every actual coordinate of the real
selected Poincare patch. No bound on a reconstructed arbitrary inverse. -/
theorem patchResidual_bound (a : Cochain n) (u : Site n→ℝ) (o : Site n)
    (R : Finset (Link n)) (P : Finset (CurlRead n)) (K : ℕ)
    (h : ∀ e∈R, AxialWitness a u o e P K) (e : Link n) (he : e∈R) :
    |subC a (gradient u) e|≤(K:ℝ)*Real.sqrt (curlEnergy a P) := by
  let A := h e he
  have hc := axialResidual_abs_bound a u o e A.pre A.tail _ A.end_eq A.val_eq A.next_eq
    (fun f hf=>curl_sqrt_energy a P f (A.reads f hf))
  exact hc.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast A.len) (Real.sqrt_nonneg _))

/-- Squared version of a true finite local axial bound. -/
theorem localSquare {x y c E:ℝ} (_hc:0≤c) (hE:0≤E)
    (h:|x|≤|y|+c*Real.sqrt E) : x^2≤2*y^2+2*c^2*E := by
  have hh := mul_self_le_mul_self (abs_nonneg x) h
  calc
    x^2 = |x|^2 := (sq_abs x).symm
    _ ≤ (|y|+c*Real.sqrt E)^2 := by nlinarith
    _ ≤ 2*|y|^2+2*(c*Real.sqrt E)^2 := by
      nlinarith [sq_nonneg (|y|-c*Real.sqrt E)]
    _ = _ := by rw [sq_abs,mul_pow,Real.sq_sqrt hE]; ring

/-- Actual fixed-lift tree-slice flat inequality at a crossing edge,
from the literal physical averaged pair/connector paths, true root
trees, and explicit axial curl witnesses of their complete patch.
The patch is supplied, not a Poincare/gap estimate. -/
theorem crossingPatchGap {S T J K I : Type}
    [Fintype S] [Nonempty S] [Fintype T] [Nonempty T]
    [Fintype J] [Fintype K] [Fintype I]
    (site : S→Site n) (site' : T→Site n)
    (path : S→S→J→List Step) (path' : T→T→K→List Step)
    (w : J→ℝ) (w' : K→ℝ) (hw0:∀ j,0≤w j) (hw'0:∀ j,0≤w' j)
    (hw : ∑ j,w j=1) (hw' : ∑ j,w' j=1)
    (he : ∀ x y j,endSigned (site x) (path x y j)=site y)
    (he' : ∀ x y j,endSigned (site' x) (path' x y j)=site' y)
    (root : S) (root' : T) (left : I→S) (right : I→T)
    (conn : I→List Step) (weight : I→ℝ) (hweight0:∀ i,0≤weight i)
    (hweight : ∑ i,weight i=1)
    (hc : ∀ i,endSigned (site (left i)) (conn i)=site' (right i))
    (a : Cochain n) (u : Site n→ℝ) (o : Site n) (e : Link n) (p q : List Step)
    (hp : endSigned (site root) p=e.1)
    (hq : endSigned (advance e.1 e.2) q=site' root')
    (ha : sumSigned a (site root) p=0) (hb : sumSigned a (advance e.1 e.2) q=0)
    (R : Finset (Link n)) (P : Finset (CurlRead n)) (Ka Kf Kc Kt : ℕ)
    (hR : ∀ f∈R,AxialWitness a u o f P Ka)
    (hpath : ∀ x y j,PathIn R Kf (site x) (path x y j))
    (hpath' : ∀ x y j,PathIn R Kf (site' x) (path' x y j))
    (hconn : ∀ i,PathIn R Kc (site (left i)) (conn i))
    (htree : PathIn R Kt (site root) (p++Sum.inl e.2::q)) :
    let Q:=rootedBond site site' path path' w w' root root' left right conn weight a
    let C:=((Kt:ℝ)+4*(Kf:ℝ)+(Kc:ℝ))*(Ka:ℝ)
    (a e)^2≤2*Q^2+2*C^2*curlEnergy a P := by
  intro Q C
  let m:ℝ := (Ka:ℝ)*Real.sqrt (curlEnergy a P)
  have hm:0≤m := by dsimp [m]; positivity
  have hres : ∀ f∈R, |subC a (gradient u) f|≤m :=
    fun f hf=>patchResidual_bound a u o R P Ka hR f hf
  have ht := pathBound R Kt (subC a (gradient u)) (site root) (p++Sum.inl e.2::q) m hm hres htree
  have hB := bond_patch_bound site site' path path' w w' hw0 hw'0 hw hw'
    root root' left right conn weight hweight0 hweight R Kf Kc (subC a (gradient u)) m hm
    hres hpath hpath' hconn
  have hx := crossingTreeResidual site site' path path' w w' hw hw' he he'
    root root' left right conn weight hweight hc a u e p q hp hq ha hb
  apply localSquare (by dsimp [C]; positivity) (curlEnergy_nonneg a P)
  change |a e|≤|Q|+C*Real.sqrt (curlEnergy a P)
  rw [hx]
  calc
    _ ≤ |Q+sumSigned (subC a (gradient u)) (site root) (p++Sum.inl e.2::q)|+
        |rootedBond site site' path path' w w' root root' left right conn weight (subC a (gradient u))| :=
      abs_sub _ _
    _ ≤ (|Q|+|sumSigned (subC a (gradient u)) (site root) (p++Sum.inl e.2::q)|)+
        |rootedBond site site' path path' w w' root root' left right conn weight (subC a (gradient u))| :=
      add_le_add_right (abs_add_le _ _) _
    _ ≤ (|Q|+(Kt:ℝ)*m)+(4*(Kf:ℝ)+(Kc:ℝ))*m := add_le_add (add_le_add_left ht _) hB
    _ = _ := by dsimp [m,C]; ring

end XuGap.ActualNativeFlatPatchGap851
#print axioms XuGap.ActualNativeFlatPatchGap851.weighted_abs
#print axioms XuGap.ActualNativeFlatPatchGap851.frame_bound
#print axioms XuGap.ActualNativeFlatPatchGap851.pathBound
#print axioms XuGap.ActualNativeFlatPatchGap851.frame_patch_bound
#print axioms XuGap.ActualNativeFlatPatchGap851.bond_patch_bound
#print axioms XuGap.ActualNativeFlatPatchGap851.curlEnergy_nonneg
#print axioms XuGap.ActualNativeFlatPatchGap851.curl_sqrt_energy
#print axioms XuGap.ActualNativeFlatPatchGap851.patchResidual_bound

#print axioms XuGap.ActualNativeFlatPatchGap851.localSquare
#print axioms XuGap.ActualNativeFlatPatchGap851.crossingPatchGap
