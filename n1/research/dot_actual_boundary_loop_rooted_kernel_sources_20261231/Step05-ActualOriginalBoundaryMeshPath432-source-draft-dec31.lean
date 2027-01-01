import Step05ActualOriginalRepairRectCuts432
import Step05ActualOriginalBoundaryFiniteFill432
import Mathlib.Tactic

/-! Actual integer rectangle boundary mesh, same-face unit paths
and adjacent/opposite face dichotomy. Derive original global
boundary ratio Lipschitz from genuine stored boundary-edge
variations. No continuous boundary path assumption. -/
namespace XuGap.ActualRepairRectCuts432
open ActualNativeFaceSelectorBall851 ActualRepairInstructionOrbit851
  ActualRepairCompactAngle851 ActualFiniteSU2OverlapU01 ActualNativeQuaternionChord851
noncomputable section

def integralContains432 (P:Rect)(x:Index):Prop:=∀j,P.lo j≤x j∧x j≤P.hi j

def actualBoundaryFaceVertex432 (P:Rect)(j:Fin 4)(b:Bool)(x:Index):Prop:=
  j∈active P∧integralContains432 P x∧
    x j=(if b then P.hi j else P.lo j)

def actualBoundaryVertex432 (P:Rect)(x:Index):Prop:=
  ∃j b,actualBoundaryFaceVertex432 P j b x

def actualIntegerL1Nat432 (x y:Index):ℕ:=∑j:Fin 4,(x j-y j).natAbs

theorem actualIntegerL1Cast432 (x y:Index):
    (actualIntegerL1Nat432 x y:ℝ)=actualBoundaryL1432 x y:=by
  unfold actualIntegerL1Nat432 actualBoundaryL1432
  push_cast
  apply Finset.sum_congr rfl
  intro j _
  exact_mod_cast (Int.natCast_natAbs (x j-y j))

theorem actualIntegerL1NatZero432 (x y:Index)(h:actualIntegerL1Nat432 x y=0):x=y:=by
  funext j
  have hh:(x j-y j).natAbs≤actualIntegerL1Nat432 x y:=
    Finset.single_le_sum (fun k _=>Nat.zero_le _) (Finset.mem_univ j)
  rw [h] at hh
  omega

def actualTowardCoordinate432 (x y:Index)(j:Fin 4):Index:=
  fun k=>if k=j then if x j<y j then x j+1 else x j-1 else x k

theorem actualTowardStaysFace432 (P:Rect)(i:Fin 4)(b:Bool)(x y:Index)(j:Fin 4)
    (hx:actualBoundaryFaceVertex432 P i b x)(hy:actualBoundaryFaceVertex432 P i b y)
    (hxy:x j≠y j):
    actualBoundaryFaceVertex432 P i b (actualTowardCoordinate432 x y j)∧
      actualIntegerL1Nat432 x (actualTowardCoordinate432 x y j)=1∧
      actualIntegerL1Nat432 (actualTowardCoordinate432 x y j) y+1=actualIntegerL1Nat432 x y:=by
  classical
  have hji:j≠i:=by
    intro he
    subst j
    exact hxy (hx.2.2.trans hy.2.2.symm)
  let z:=actualTowardCoordinate432 x y j
  have hz:actualBoundaryFaceVertex432 P i b z:=by
    refine ⟨hx.1,?_,?_⟩
    · intro k
      by_cases he:k=j
      · subst k
        have h1:=hx.2.1 j
        have h2:=hy.2.1 j
        by_cases h:x j<y j <;> simp [z,actualTowardCoordinate432,h] <;> omega
      · simpa [z,actualTowardCoordinate432,he] using hx.2.1 k
    · simpa [z,actualTowardCoordinate432,Ne.symm hji] using hx.2.2
  have hStep:actualIntegerL1Nat432 x z=1:=by
    unfold actualIntegerL1Nat432
    rw [←Finset.sum_erase_add _ _ (Finset.mem_univ j)]
    have hz0:∑k∈Finset.univ.erase j,(x k-z k).natAbs=0:=by
      apply Finset.sum_eq_zero
      intro k hk
      have hk':k≠j:=(Finset.mem_erase.mp hk).1
      simp [z,actualTowardCoordinate432,hk']
    rw [hz0,zero_add]
    by_cases hh:x j<y j <;> simp [z,actualTowardCoordinate432,hh]
  have hDown:actualIntegerL1Nat432 z y+1=actualIntegerL1Nat432 x y:=by
    unfold actualIntegerL1Nat432
    rw [←Finset.sum_erase_add _ _ (Finset.mem_univ j),
      ←Finset.sum_erase_add _ _ (Finset.mem_univ j)]
    have he:∑k∈Finset.univ.erase j,(z k-y k).natAbs=
      ∑k∈Finset.univ.erase j,(x k-y k).natAbs:=by
      apply Finset.sum_congr rfl
      intro k hk
      have hk':k≠j:=(Finset.mem_erase.mp hk).1
      simp [z,actualTowardCoordinate432,hk']
    rw [he]
    by_cases hh:x j<y j
    · simp [z,actualTowardCoordinate432,hh]
      omega
    · simp [z,actualTowardCoordinate432,hh]
      omega
  exact ⟨hz,hStep,hDown⟩

/-- Same actual face: unit monotone path induction in native integer
distance. Edge input is only on actual boundary grid neighbors. -/
theorem actualSameFaceRatioLipschitz432 (P:Rect)(ratio:Index→SU2)(A:ℝ)(hA:0≤A)
    (hEdge:∀i b x y,actualBoundaryFaceVertex432 P i b x→actualBoundaryFaceVertex432 P i b y→
      actualIntegerL1Nat432 x y=1→chord (ratio x*(ratio y)⁻¹)≤A)
    (i:Fin 4)(b:Bool)(x y:Index)
    (hx:actualBoundaryFaceVertex432 P i b x)(hy:actualBoundaryFaceVertex432 P i b y):
    chord (ratio x*(ratio y)⁻¹)≤A*actualBoundaryL1432 x y:=by
  rw [←actualIntegerL1Cast432]
  generalize hN:actualIntegerL1Nat432 x y=k
  induction k generalizing x with
  | zero =>
    have he:=actualIntegerL1NatZero432 x y hN
    subst x
    simp [mul_inv_cancel,ActualRepairLocalNet851.chordOne]
  | succ k ih =>
    have hne:x≠y:=by
      intro h;subst x
      simp [actualIntegerL1Nat432] at hN
    have hj:∃j,x j≠y j:=by
      by_contra h;push_neg at h;exact hne (funext h)
    obtain ⟨j,hj⟩:=hj
    let z:=actualTowardCoordinate432 x y j
    obtain ⟨hz,hStep,hDown⟩:=actualTowardStaysFace432 P i b x y j hx hy hj
    have hEdge':chord (ratio x*(ratio z)⁻¹)≤A:=
      hEdge i b x z hx hz hStep
    have hN':actualIntegerL1Nat432 z y=k:=by omega
    have hTail:=ih z hz hN'
    have he:ratio x*(ratio y)⁻¹=
      (ratio x*(ratio z)⁻¹)*(ratio z*(ratio y)⁻¹):=by group
    rw [he]
    exact (nativeChordMul _ _).trans (by push_cast;linarith)

/-- Any two boundary mesh vertices lie on equal, adjacent or
opposite actual facets. Adjacent faces use the intersection
point with coordinates copied from original vertices (no extra
detours); opposite faces have separation at least C0. -/
theorem actualBoundaryRatioLipschitz432 (P:Rect)(ratio:Index→SU2)
    (C0:ℕ)(hC:0<C0)(hw:∀j∈active P,(C0:ℤ)≤P.hi j-P.lo j)
    (K:ℝ)(hK:0≤K)
    (hEdge:∀i b x y,actualBoundaryFaceVertex432 P i b x→actualBoundaryFaceVertex432 P i b y→
      actualIntegerL1Nat432 x y=1→chord (ratio x*(ratio y)⁻¹)≤K/(C0:ℝ))
    (x y:Index)(hx:actualBoundaryVertex432 P x)(hy:actualBoundaryVertex432 P y):
    chord (ratio x*(ratio y)⁻¹)≤max K 2/(C0:ℝ)*actualBoundaryL1432 x y:=by
  classical
  obtain ⟨i,b,hx⟩:=hx
  obtain ⟨j,b',hy⟩:=hy
  have hCq:(0:ℝ)<C0:=by exact_mod_cast hC
  have hEdge':∀i b u v,actualBoundaryFaceVertex432 P i b u→actualBoundaryFaceVertex432 P i b v→
      actualIntegerL1Nat432 u v=1→chord (ratio u*(ratio v)⁻¹)≤max K 2/(C0:ℝ):=by
    intro i b u v hu hv h
    exact (hEdge i b u v hu hv h).trans (div_le_div_of_nonneg_right (le_max_left _ _) hCq.le)
  let A:=max K 2/(C0:ℝ)
  have hA:0≤A:=by dsimp [A];positivity [le_max_right K (2:ℝ)]
  by_cases hij:i=j
  · subst j
    by_cases hb:b=b'
    · subst b'
      exact actualSameFaceRatioLipschitz432 P ratio A hA hEdge' i b x y hx hy
    · have hsep:(C0:ℤ)≤|x i-y i|:=by
        have hi:=hw i hx.1
        have h1:=hx.2.2
        have h2:=hy.2.2
        cases b <;> cases b' <;> simp_all <;>
          first | rw [abs_of_nonneg (by omega)];omega | rw [abs_of_nonpos (by omega)];omega
      have hD: (C0:ℝ)≤actualBoundaryL1432 x y:=by
        have hs:|(x i-y i:ℤ):ℝ|≤actualBoundaryL1432 x y:=
          Finset.single_le_sum (fun k _=>abs_nonneg _) (Finset.mem_univ i)
        exact (by exact_mod_cast hsep).trans hs
      have hCap:=ActualNativeCurvatureChord851.chord_le_two (ratio x*(ratio y)⁻¹)
      apply hCap.trans
      have hM:2≤max K 2:=le_max_right _ _
      have h1:2*(C0:ℝ)≤(max K 2)*actualBoundaryL1432 x y:=by nlinarith
      rw [div_mul_eq_mul_div]
      exact (le_div_iff₀ hCq).mpr h1
  · let z:Index:=fun k=>if k=j then y k else x k
    have hzI:actualBoundaryFaceVertex432 P i b z:=by
      refine ⟨hx.1,?_,?_⟩
      · intro k;by_cases he:k=j <;> simp [z,he,hx.2.1,hy.2.1]
      · simpa [z,hij] using hx.2.2
    have hzJ:actualBoundaryFaceVertex432 P j b' z:=by
      refine ⟨hy.1,hzI.2.1,?_⟩
      simpa [z] using hy.2.2
    have hEq:actualBoundaryL1432 x z+actualBoundaryL1432 z y=actualBoundaryL1432 x y:=by
      unfold actualBoundaryL1432
      rw [←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      by_cases he:k=j <;> simp [z,he]
    have h1:=actualSameFaceRatioLipschitz432 P ratio A hA hEdge' i b x z hx hzI
    have h2:=actualSameFaceRatioLipschitz432 P ratio A hA hEdge' j b' z y hzJ hy
    have he:ratio x*(ratio y)⁻¹=(ratio x*(ratio z)⁻¹)*(ratio z*(ratio y)⁻¹):=by group
    rw [he]
    exact (nativeChordMul _ _).trans (by change _≤A*actualBoundaryL1432 x y; nlinarith)

end
end XuGap.ActualRepairRectCuts432
