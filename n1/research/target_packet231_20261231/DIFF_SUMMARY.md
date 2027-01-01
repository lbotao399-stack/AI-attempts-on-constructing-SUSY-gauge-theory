# Worker 17 (`Packet231 & QuickUnlocks`) — Exact Diff Summary vs `origin/main` (`1213859fe`)
- **Repository**: `astra-side-formal-1230` (`origin/main` at `1213859fe`)
- **Build node**: `pro5kvrdma5` (`Lean 4.32.0`, `--trust=0`, `-DwarningAsError=true`, `CUDA_VISIBLE_DEVICES=""`, `nice -n 10`)
- **Read-only bases**: `work171_many/manyfields/`, `work171_many/paper_union/`, `work170_oscore/` (`TargetReconstruction/Statements/PointsFromWords.olean`), `avgtree/`
- **Statement preservation**: Exact theorem statements preserved across all 8 target modules (zero weakening; only minimal Lean 4.32 syntax/tactic/linter fixes).

> **Note on `ActualPhysicalHalfWordPhase432.lean`**: `origin/main` contains two copies: `n1/research/native_step05_actual_packing_and_roster_20261231/packing/ActualPhysicalHalfWordPhase432.lean` (older, fails on `generalize` at line 33 and unused `if_false`) and `n1/research/native_referee_source_packet202_20261231/native-replayed/ActualPhysicalHalfWordPhase432.lean` (already fixed upstream). We used the `packet202` `origin/main` file directly with **0 lines changed**.

## Summary Table
| File | Role | `origin/main` Path | Lines Changed |
|---|---|---|---|
| `ActualHardTwoRotatedParent432.lean` | TARGET (Cluster 1: Packet 231 HardTwo/MinPhysical) | `n1/research/native_referee_source_packet231_20261231/ActualHardTwoRotatedParent432.lean` | +22 / -9 |
| `ActualMinPhysicalComparisonColumns432.lean` | TARGET (Cluster 1: Packet 231 HardTwo/MinPhysical) | `n1/research/native_referee_source_packet231_20261231/ActualMinPhysicalComparisonColumns432.lean` | +1 / -1 |
| `ActualMinPhysicalSignedPlacementAverage432.lean` | TARGET (Cluster 1: Packet 231 HardTwo/MinPhysical) | `n1/research/native_referee_source_packet231_20261231/ActualMinPhysicalSignedPlacementAverage432.lean` | +12 / -3 |
| `ActualPhysicalHalfWordPhase432.lean` | TARGET (Cluster 2: Packet 221 Physical Upper Read) | `n1/research/native_referee_source_packet202_20261231/native-replayed/ActualPhysicalHalfWordPhase432.lean` | 0 (byte-for-byte identical) |
| `ActualPhysicalUpperRead432.lean` | TARGET (Cluster 2: Packet 221 Physical Upper Read) | `n1/research/native_referee_source_packet221_20261231/ActualPhysicalUpperRead432.lean` | 0 (byte-for-byte identical) |
| `ActualPrePointDirection432.lean` | TARGET (Cluster 3: Packet 206/231/232 PrePoint) | `n1/research/native_referee_source_packet206_20261231/native-drafts/ActualPrePointDirection432.lean` | +11 / -9 |
| `ActualPrePointQuaternionReflection432.lean` | TARGET (Cluster 3: Packet 206/231/232 PrePoint) | `n1/research/native_referee_source_packet232_20261231/ActualPrePointQuaternionReflection432.lean` | 0 (byte-for-byte identical) |
| `ActualPrePointNullQuotient432.lean` | TARGET (Cluster 3: Packet 206/231/232 PrePoint) | `n1/research/native_referee_source_packet231_20261231/ActualPrePointNullQuotient432.lean` | +5 / -4 |
| `ActualHardTwoSignedFiberFlip432.lean` | Helper dep (QuickPack, Cluster 1) | `n1/research/native_referee_source_packet231_20261231/ActualHardTwoSignedFiberFlip432.lean` | +2 / -2 |
| `NativeCAR432.lean` | Helper dep (QuickPack, Cluster 2) | `n1/research/overlap_actual_source_20261231/auxiliary-midpoint/NativeCAR432.lean` | 0 (byte-for-byte identical) |
| `ActualHeatHalfWord432.lean` | Helper dep (QuickPack, Cluster 2) | `n1/research/overlap_actual_source_20261231/auxiliary-midpoint/ActualHeatHalfWord432.lean` | 0 (byte-for-byte identical) |
| `NativeHalfWordBinding432.lean` | Helper dep (QuickPack, Cluster 2) | `n1/research/overlap_actual_source_20261231/auxiliary-midpoint/NativeHalfWordBinding432.lean` | 0 (byte-for-byte identical) |
| `ActualPrePointCanonicalPoints432.lean` | Helper dep (Cluster 3) | `n1/research/native_referee_source_packet224_20261231/ActualPrePointCanonicalPoints432.lean` | +4 / -2 |
| `ActualPrePointProfileRead432.lean` | Helper dep (Cluster 3) | `n1/research/native_referee_source_packet228_20261231/ActualPrePointProfileRead432.lean` | +26 / -18 |

## Exact Unified Diffs

### `ActualHardTwoRotatedParent432.lean` (TARGET (Cluster 1: Packet 231 HardTwo/MinPhysical))

```diff
--- origin/main:n1/research/native_referee_source_packet231_20261231/ActualHardTwoRotatedParent432.lean
+++ TargetPacket231/ActualHardTwoRotatedParent432.lean
@@ -28,10 +28,14 @@
   rw [ZMod.val_natCast]
   by_cases h:2*(x i).val+1+(e i).val<2*N.val
-  · rw [Nat.mod_eq_of_lt (by simpa using h)]
+  · rw [Nat.mod_eq_of_lt (by change 2*(x i).val+1+(e i).val < N.val*2; omega)]
     have hq:(2*(x i).val+1+(e i).val+2*N.val-1)/2=(x i).val+N.val:=by omega
     simp [hq]
   · have hh:2*(x i).val+1+(e i).val=2*N.val:=by omega
     rw [hh]
-    simp
+    have hmod:(2*N.val)%(N*2).val=0:=by
+      change (2*N.val)%(N.val*2)=0
+      rw [mul_comm,Nat.mod_self]
+    rw [hmod]
+    simp only [zero_add]
     have heq:(2*N.val-1)/2=(x i).val:=by omega
     simp [heq]
@@ -60,5 +64,5 @@
     have hN:0<N.val:=N.pos
     have hm:(((x i).val:ℤ)+((e i).val:ℤ)+
-        (((-x i-(e i).val:ZMod N.val).val):ℤ))%(N.val:ℤ))=0:=by
+        (((-x i-(e i).val:ZMod N.val).val):ℤ))%(N.val:ℤ)=0:=by
       apply Int.emod_eq_zero_of_dvd
       rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
@@ -72,10 +76,16 @@
         (((-x i-(e i).val:ZMod N.val).val):ℤ))*2:ℤ):ZMod (N*2).val)=0:=by
         rw [hk]
-        push_cast
-        norm_num [show (N.val:ZMod (N*2).val)*2=0 by
-          rw [←Nat.cast_ofNat,←Nat.cast_mul]; simp]
-      push_cast at hk'
+        have hN2:(N.val:ZMod (N*2).val)*2=0:=by
+          have h2:((N.val*2:ℕ):ZMod (N*2).val)=0:=ZMod.natCast_self _
+          rw [Nat.cast_mul,Nat.cast_ofNat] at h2
+          exact h2
+        simp only [Int.cast_mul,Int.cast_natCast,Int.cast_ofNat]
+        calc
+          (N.val:ZMod (N*2).val)*(k:ZMod (N*2).val)*2
+              = ((N.val:ZMod (N*2).val)*2)*(k:ZMod (N*2).val) := by ring
+          _ = 0 := by rw [hN2,zero_mul]
+      simp only [Int.cast_mul,Int.cast_add,Int.cast_natCast,Int.cast_ofNat] at hk'
       linear_combination hk'
-    push_cast
+    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
     rw [hz]
     ring
@@ -96,5 +106,8 @@
     actualHardFineFlip N mask (actualHardFineFlip N mask y)=y:=by
   funext i
-  cases h:mask i <;> simp [actualHardFineFlip,h]
+  cases h:mask i
+  · simp [actualHardFineFlip,h]
+  · simp [actualHardFineFlip,h]
+    exact sub_sub_cancel _ _
 
 theorem actualHardFlipLocalParent_covariant (mask:Fin 4→Bool)(y:Paper.Lattice (N*2)):
```

### `ActualMinPhysicalComparisonColumns432.lean` (TARGET (Cluster 1: Packet 231 HardTwo/MinPhysical))

```diff
--- origin/main:n1/research/native_referee_source_packet231_20261231/ActualMinPhysicalComparisonColumns432.lean
+++ TargetPacket231/ActualMinPhysicalComparisonColumns432.lean
@@ -75,5 +75,5 @@
 /-- Literal CurrentComparison(1), without the later common a^4
 smearing factor. w=3: n=0,k=2; w=7/2: n=1,k=1. -/
-def actualCurrentPairColumns (t h:ℝ)(M:List (Matrix ActualIncreasingSpinPair ActualIncreasingSpinPair ℂ)):
+def actualCurrentPairColumns (_t h:ℝ)(M:List (Matrix ActualIncreasingSpinPair ActualIncreasingSpinPair ℂ)):
     Matrix ActualIncreasingSpinPair ActualIncreasingSpinPair ℂ:=
   ((h:ℂ)⁻¹)^2 • actualMinOrderedInverse M
```

### `ActualMinPhysicalSignedPlacementAverage432.lean` (TARGET (Cluster 1: Packet 231 HardTwo/MinPhysical))

```diff
--- origin/main:n1/research/native_referee_source_packet231_20261231/ActualMinPhysicalSignedPlacementAverage432.lean
+++ TargetPacket231/ActualMinPhysicalSignedPlacementAverage432.lean
@@ -19,4 +19,5 @@
   ((Fintype.card G:ℂ)⁻¹) • ∑g:G,DO g*T*DI g⁻¹
 
+omit [DecidableEq F] [DecidableEq E] in
 theorem actualPhysicalOrientationAverage_intertwines
     (hI:∀g h,DI (g*h)=DI g*DI h)
@@ -40,7 +41,8 @@
       apply Finset.sum_congr rfl
       intro g _
-      rw [hO,mul_inv_rev]
+      rw [hO,_root_.mul_inv_rev]
       simp [Matrix.mul_assoc]
 
+omit [DecidableEq E] in
 /-- Invert actual finite normalized reading matrix after signed
 placement. Uniqueness of the normalized column follows by its
@@ -50,6 +52,13 @@
     (hM:IsUnit M)(hR:R*Din=Dout*R)(hTurn:M*Din=Din*M):
     (R*M⁻¹)*Din=Dout*(R*M⁻¹):=by
-  rw [Matrix.mul_assoc,actualMinInverseCommutes Din M hM hTurn,
-    ←Matrix.mul_assoc,hR,Matrix.mul_assoc]
+  have hL:M⁻¹*M=1:=Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hM)
+  have hR':M*M⁻¹=1:=Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hM)
+  have hMinv:M⁻¹*Din=Din*M⁻¹:=by
+    calc
+      M⁻¹*Din=M⁻¹*Din*(M*M⁻¹):=by rw [hR',mul_one]
+      _=M⁻¹*(Din*M)*M⁻¹:=by simp [Matrix.mul_assoc]
+      _=M⁻¹*(M*Din)*M⁻¹:=by rw [hTurn]
+      _=Din*M⁻¹:=by rw [←Matrix.mul_assoc M⁻¹ M Din,hL,one_mul]
+  rw [Matrix.mul_assoc,hMinv,←Matrix.mul_assoc,hR,Matrix.mul_assoc]
 
 end Step17Source.Occupied.Marked
```

### `ActualPrePointDirection432.lean` (TARGET (Cluster 3: Packet 206/231/232 PrePoint))

```diff
--- origin/main:n1/research/native_referee_source_packet206_20261231/native-drafts/ActualPrePointDirection432.lean
+++ TargetPacket231/ActualPrePointDirection432.lean
@@ -20,7 +20,7 @@
   rw [directionPolynomial,Polynomial.finsetSum_coeff]
   rw [Finset.sum_eq_single μ]
-  · simp [Polynomial.coeff_C_mul_X_pow]
+  · simp
   · intro b _ hb
-    simp [Polynomial.coeff_C_mul_X_pow,show μ.val≠b.val from
+    simp [show μ.val≠b.val from
       fun h=>hb (Fin.ext h.symm)]
   · simp
@@ -45,5 +45,5 @@
     by_cases h : ij.1=ij.2
     · simp [bad,h]
-    · rw [bad,if_neg h]
+    · simp only [bad,if_neg h]
       apply Polynomial.finite_setOf_isRoot
       intro hz
@@ -86,5 +86,6 @@
   fin_cases i <;> fin_cases j <;>
     simp [directionMove,quaternion,Paper.pauli,Fin.sum_univ_three,Matrix.mul_apply,
-      Fin.sum_univ_two,Matrix.conjTranspose_apply,Matrix.one_apply] <;> ring
+      Fin.sum_univ_two,Matrix.conjTranspose_apply,Matrix.one_apply] <;>
+    (ring_nf; simp [Complex.I_sq]; ring)
 
 theorem actualDirectionDet (n : Space)
@@ -92,8 +93,9 @@
     Matrix.det ((quaternion n)ᴴ)=1 := by
   have hc : ((n 0:ℂ)^2+(n 1:ℂ)^2+(n 2:ℂ)^2+(n 3:ℂ)^2)=1 := by
-    exact_mod_cast hn
+    simpa using congrArg Complex.ofReal hn
   rw [Matrix.det_fin_two]
-  simp [quaternion,Paper.pauli,Fin.sum_univ_three,Matrix.conjTranspose_apply,
-    Matrix.one_apply]
+  simp [quaternion,Paper.pauli,Fin.sum_univ_three,Matrix.conjTranspose_apply]
+  ring_nf
+  simp [Complex.I_sq]
   linear_combination hc
 
@@ -103,10 +105,10 @@
   rw [Matrix.mem_unitaryGroup_iff]
   have hc : ((n 0:ℂ)^2+(n 1:ℂ)^2+(n 2:ℂ)^2+(n 3:ℂ)^2)=1 := by
-    exact_mod_cast hn
+    simpa using congrArg Complex.ofReal hn
   ext i j
   fin_cases i <;> fin_cases j <;>
     simp [quaternion,Paper.pauli,Fin.sum_univ_three,Matrix.mul_apply,
       Fin.sum_univ_two,Matrix.conjTranspose_apply,Matrix.one_apply,Matrix.star_eq_conjTranspose] <;>
-    first | ring | linear_combination hc
+    (ring_nf; try simp [Complex.I_sq]; try linear_combination hc)
 
 /-- Explicit normalized polynomial direction. The first component
```

### `ActualPrePointNullQuotient432.lean` (TARGET (Cluster 3: Packet 206/231/232 PrePoint))

```diff
--- origin/main:n1/research/native_referee_source_packet231_20261231/ActualPrePointNullQuotient432.lean
+++ TargetPacket231/ActualPrePointNullQuotient432.lean
@@ -166,5 +166,5 @@
 theorem actualDistinctProfileRadius {k : ℕ} (x : Fin k→Space)
     (hx : Function.Injective x) :
-    ∃ r>0,∀ i j,i≠j→r+r<dist (x i) (x j) := by
+    ∃ r>0,∀ i j,i≠j → r+r<dist (x i) (x j) := by
   classical
   let pairs := (Finset.univ : Finset (Fin k×Fin k)).filter fun p=>p.1≠p.2
@@ -173,4 +173,5 @@
   let d := D.min' hD
   have hd : 0<d := by
+    dsimp only [d]
     rcases Finset.mem_insert.mp (D.min'_mem hD) with he|he
     · rw [he]; norm_num
@@ -180,5 +181,5 @@
   refine ⟨d/4,by positivity,?_⟩
   intro i j hij
-  have hm : dist (x i) (x j)∈D := Finset.mem_insert_of_mem _
+  have hm : dist (x i) (x j)∈D := Finset.mem_insert_of_mem
     (Finset.mem_image.mpr ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩,rfl⟩)
   have hb := D.min'_le _ hm
@@ -217,5 +218,5 @@
       · rw [h k i w y hy,mul_zero]
       · unfold Function.Injective at hy
-        push_neg at hy
+        push Not at hy
         obtain ⟨p,q,hpq,hne⟩ := hy
         have hd : Disjoint (tsupport (η p)) (tsupport (η q)) := by
@@ -226,5 +227,5 @@
         have hz : η p (y p)=0 ∨ η q (y q)=0 := by
           by_contra hn
-          push_neg at hn
+          push Not at hn
           have hp : y p∈tsupport (η p) := subset_closure hn.1
           have hq : y q∈tsupport (η q) := subset_closure hn.2
```

### `ActualHardTwoSignedFiberFlip432.lean` (Helper dep (QuickPack, Cluster 1))

```diff
--- origin/main:n1/research/native_referee_source_packet231_20261231/ActualHardTwoSignedFiberFlip432.lean
+++ TargetPacket231/ActualHardTwoSignedFiberFlip432.lean
@@ -28,6 +28,6 @@
     actualFlippedHardTwoPair (actualFlippedHardTwoPair H V).1
       (actualFlippedHardTwoPair H V).2=(H,V):=by
-  simp [actualFlippedHardTwoPair]
-  group
+  simp only [actualFlippedHardTwoPair, Prod.mk.injEq]
+  constructor <;> group
 
 /-- One actual selected coarse e's held first coordinate becomes
```

### `ActualPrePointCanonicalPoints432.lean` (Helper dep (Cluster 3))

```diff
--- origin/main:n1/research/native_referee_source_packet224_20261231/ActualPrePointCanonicalPoints432.lean
+++ TargetPacket231/ActualPrePointCanonicalPoints432.lean
@@ -1,3 +1,4 @@
-import ActualPrePointTensorBump432
+import Mathlib.Analysis.Calculus.BumpFunction.Normed
+import Mathlib.MeasureTheory.Integral.Pi
 import TargetReconstruction.Statements.PointsFromWords
 
@@ -39,8 +40,9 @@
     norm_num
 
-theorem actualProfileAtMono {r s : ℝ} (h : r≤s) (a : Space)
+theorem actualProfileAtMono {r s : ℝ} (h : r ≤ s) (a : Space)
     (η : Test) (hη : ProfileAt r a η) : ProfileAt s a η :=
   ⟨hη.1.trans (Metric.closedBall_subset_closedBall h),hη.2⟩
 
+omit [AddCommGroup V] [Module ℂ V] in
 /-- All-profile point source is genuinely unique (the existence
 of actual profiles precludes vacuous uniqueness). -/
```

### `ActualPrePointProfileRead432.lean` (Helper dep (Cluster 3))

```diff
--- origin/main:n1/research/native_referee_source_packet228_20261231/ActualPrePointProfileRead432.lean
+++ TargetPacket231/ActualPrePointProfileRead432.lean
@@ -26,5 +26,5 @@
     simpa [f,he] using ht
   have hs (i : Fin k) : tsupport (f i)⊆Metric.closedBall (x i) r := by
-    apply Subset.trans _ (hη i).1
+    apply Set.Subset.trans _ (hη i).1
     apply closure_mono
     intro y hy
@@ -35,8 +35,8 @@
   have hi (i : Fin k) : Integrable (f i) :=
     (Complex.continuous_re.comp (η i).continuous).integrable_of_hasCompactSupport
-      (isCompact_closedBall.of_isClosed_subset isClosed_closure (hs i))
+      ((isCompact_closedBall (x i) r).of_isClosed_subset isClosed_closure (hs i))
   have hi1 (i : Fin k) : (∫ y,f i y)=1 := by
     have hc : Integrable (⇑(η i)) := (η i).continuous.integrable_of_hasCompactSupport
-      (isCompact_closedBall.of_isClosed_subset isClosed_closure (hη i).1)
+      ((isCompact_closedBall (x i) r).of_isClosed_subset isClosed_closure (hη i).1)
     change (∫ y,Complex.reCLM (η i y))=1
     rw [Complex.reCLM.integral_comp_comm hc,(hη i).2.2]
@@ -46,9 +46,11 @@
   · intro y
     exact Finset.prod_nonneg fun i _=>hp i _
-  · rw [ρ,integral_fintype_prod_volume_eq_prod]
+  · dsimp only [ρ]
+    rw [integral_fintype_prod_volume_eq_prod]
     simp [hi1]
   · intro y
-    simp only [hf]
+    simp only [hf,ρ]
     push_cast
+    rfl
   · apply closure_minimal _ Metric.isClosed_closedBall
     intro y hy
@@ -58,7 +60,8 @@
     exact hs i (subset_closure hne)
 
+omit [AddCommGroup V] [Module ℂ V] in
 theorem actualCompactPointEstimate
     (W : Word V→ℂ) {k : ℕ} (x : Fin k→Space) (v : Fin k→V)
-    (G : (Fin k→Space)→ℂ) (r ε : ℝ) (hr : 0<r) (he : 0≤ε)
+    (G : (Fin k→Space)→ℂ) (r ε : ℝ) (hr : 0<r) (_he : 0≤ε)
     (η : Fin k→Test) (hη : ∀ i,ProfileAt r (x i) (η i))
     (close : ∀ y∈Metric.closedBall x r,‖G y-G x‖≤ε)
@@ -72,11 +75,13 @@
   obtain ⟨hI,hW⟩ := read ρ hfactor hsupp
   let F (y : Fin k→Space) := ρ y • (G y-G x)
-  have hF : Integrable F := by
-    simpa only [F,smul_sub] using hI.sub (hρ.smul_const (G x))
+  have hF : Integrable F :=
+    (hI.sub (hρ.smul_const (G x))).congr (Filter.Eventually.of_forall fun y => by
+      simp [F,smul_sub])
   have hval : (∫ y,F y)=W (List.ofFn fun i=>(v i,η i))-G x := by
     simp only [F,smul_sub]
     rw [integral_sub hI (hρ.smul_const _),integral_smul_const,hint,one_smul,←hW]
   have hnorm (y : Fin k→Space) : ‖F y‖≤ε*ρ y := by
-    rw [F,norm_smul,Real.norm_eq_abs,abs_of_nonneg (hpos y),mul_comm ε]
+    dsimp only [F]
+    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hpos y),mul_comm ε]
     by_cases hy : y∈tsupport ρ
     · exact mul_le_mul_of_nonneg_left (close y (hsupp hy)) (hpos y)
@@ -91,4 +96,5 @@
     _ = ε := by rw [integral_const_mul,hint,mul_one]
 
+omit [AddCommGroup V] [Module ℂ V] in
 /-- At a distinct tuple the actual profiles with disjoint
 closed-ball supports form a legal physical word. -/
@@ -96,10 +102,10 @@
     (x : Fin k→Space) (v : Fin k→V) (η : Fin k→Test)
     (hη : ∀ i,ProfileAt r (x i) (η i))
-    (sep : ∀ i j,i≠j→r+r<dist (x i) (x j)) :
+    (sep : ∀ i j,i≠j → r+r<dist (x i) (x j)) :
     Disjoined (List.ofFn fun i=>(v i,η i)) := by
   refine ⟨?_,?_⟩
   · intro e he
     obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
-    exact isCompact_closedBall.of_isClosed_subset isClosed_closure (hη i).1
+    exact (isCompact_closedBall (x i) r).of_isClosed_subset isClosed_closure (hη i).1
   · rw [List.pairwise_ofFn]
     intro i j hij
@@ -119,4 +125,5 @@
   intro ε hε
   have hs : {y : Fin k→Space | ‖G k y v-G k x v‖<ε}∈𝓝 x := by
+    change ∀ᶠ y in 𝓝 x, ‖G k y v-G k x v‖<ε
     simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp hcontinuous.tendsto ε hε
   obtain ⟨s,hspos,hsub⟩ := Metric.mem_nhds_iff.mp hs
@@ -126,4 +133,5 @@
   let d := D.min' hD
   have hd : 0<d := by
+    dsimp only [d]
     rcases Finset.mem_insert.mp (D.min'_mem hD) with he|he
     · rw [he]; norm_num
@@ -136,5 +144,5 @@
   intro η hη
   have hsep (i j : Fin k) (hij : i≠j) : r+r<dist (x i) (x j) := by
-    have hD' : dist (x i) (x j)∈D := Finset.mem_insert_of_mem _
+    have hD' : dist (x i) (x j)∈D := Finset.mem_insert_of_mem
       (Finset.mem_image.mpr ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩,rfl⟩)
     have hl := D.min'_le _ hD'
@@ -145,5 +153,5 @@
   refine actualCompactPointEstimate W x v (fun y=>G k y v) r ε hr hε.le η hη ?_ ?_
   · intro y hy
-    have hr' : r≤s/2 := min_le_left _ _
+    have hr' : r ≤ s / 2 := min_le_left _ _
     have hy' : y∈Metric.ball x s := by
       apply Metric.mem_ball.mpr
@@ -186,5 +194,5 @@
   · have hcoll : ∃ i j : Fin w.length,y i=y j ∧ i≠j := by
       unfold Function.Injective at hinj
-      push_neg at hinj
+      push Not at hinj
       exact hinj
     obtain ⟨i,j,hij,hne⟩ := hcoll
@@ -195,13 +203,13 @@
     have hzero : (w.get i).2 (y i)=0 ∨ (w.get j).2 (y j)=0 := by
       by_contra h
-      push_neg at h
+      push Not at h
       have hi : y i∈tsupport (w.get i).2 := subset_closure h.1
       have hj : y j∈tsupport (w.get j).2 := subset_closure h.2
       rw [←hij] at hj
       exact Set.disjoint_left.mp hd hi hj
-    have hz : (∏ l,(w.get l).2 (y l))=0 := by
+    have hz : (∏ l : Fin w.length, w[l.val].2 (y l))=0 := by
       rcases hzero with h|h
-      · exact Finset.prod_eq_zero (Finset.mem_univ i) h
-      · exact Finset.prod_eq_zero (Finset.mem_univ j) h
+      · exact Finset.prod_eq_zero (Finset.mem_univ i) (by simpa using h)
+      · exact Finset.prod_eq_zero (Finset.mem_univ j) (by simpa using h)
     simp [hz]
 
```
