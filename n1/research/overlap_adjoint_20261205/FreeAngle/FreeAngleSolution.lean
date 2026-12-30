import FreeAngleSpin

/-!
# The retained chiral output and a subtraction at the principal alias
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix InnerProductSpace
open XuGap.MagneticSpin947
open XuGap.ActualNativeQColor (SOp)
open XuGap.NativeSmoothBandRealDenom947
open XuGap.NativeActualSmoothBand947
open XuGap.NativeSmoothBandAlias947 XuGap.NativeSmoothBandAliasSum947
open XuGap.NativeSmoothBandVector947 XuGap.NativeSmoothBandSpin947
open XuGap.ActualNativeBandInvolution XuGap.ActualNativeBandSignHaar
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 150000

def collect {J : Type} [Fintype J] (t : J → ℂ) (u : J → Spin) : Spin := ∑ j, t j • u j

theorem collect_sub {J : Type} [Fintype J] (t : J → ℂ) (u v : J → Spin) :
    collect t (fun j => u j-v j) = collect t u - collect t v := by
  simp only [collect,smul_sub,Finset.sum_sub_distrib]

def pushPlus (l : ℕ) (p : Momentum) (u : Digit (oddSide l) → Spin) (w : Spin) :=
  fun j => posSpin (u j) + coeffMode l p j • posSpin w

def pushMinus (l : ℕ) (p : Momentum) (u : Digit (oddSide l) → Spin) (w : Spin) :=
  collect (coeffMode l p) (fun j => negSpin (u j)) + negSpin w

def firstSlot (l : ℕ) (p : Momentum) (f : Digit (oddSide l) → Spin) :=
  (coeffMode l p (central l))⁻¹ • f (central l)

def remainderRow (l : ℕ) (p : Momentum) (f : Digit (oddSide l) → Spin) :=
  fun j => f j - coeffMode l p j • firstSlot l p f

def reading (l k : ℕ) (p : Momentum) (f : Digit (oddSide l) → Spin) (g : Spin) :=
  firstSlot l p f + g - collect (coeffMode l p)
    (fun j => mode l k p j (remainderRow l p f j))

variable (l k : ℕ) (p : Momentum) (hp : ∀ i, |p i| ≤ Real.pi)
variable (u : Digit (oddSide l) → Spin) (w : Spin)

theorem pushPlus_fixed (j : Digit (oddSide l)) :
    posSpin (pushPlus l p u w j) = pushPlus l p u w j := by
  rw [pushPlus,map_add,map_smul,pos_idem,pos_idem]

theorem pushMinus_fixed : negSpin (pushMinus l p u w) = pushMinus l p u w := by
  simp only [pushMinus,collect,map_add,map_sum,map_smul,neg_idem]

include hp in
theorem remainder_center (f : Digit (oddSide l) → Spin) :
    remainderRow l p f (central l) = 0 := by
  rw [remainderRow,firstSlot,smul_inv_smul₀ (coeff_nonzero l p hp),sub_self]

include hp in
theorem first_output : firstSlot l p (pushPlus l p u w) =
    firstSlot l p (fun j => posSpin (u j)) + posSpin w := by
  rw [firstSlot,pushPlus,smul_add,inv_smul_smul₀ (coeff_nonzero l p hp)]
  rfl

include hp in
theorem remainder_output (j : Digit (oddSide l)) :
    remainderRow l p (pushPlus l p u w) j =
      posSpin (u j) - coeffMode l p j • firstSlot l p (fun i => posSpin (u i)) := by
  rw [remainderRow,first_output l p hp,smul_add,pushPlus]
  abel

def modeError (l k : ℕ) (p : Momentum) (u : Digit (oddSide l) → Spin) (j : Digit (oddSide l)) :=
  negSpin (u j) - mode l k p j (posSpin (u j))

include hp in
theorem read_output :
    reading l k p (pushPlus l p u w) (pushMinus l p u w) - w =
      firstSlot l p (fun j => posSpin (u j)) +
      slope (smoothBandWidth (joinHalf l k) p) (firstSlot l p (fun j => posSpin (u j))) +
      collect (coeffMode l p) (modeError l k p u) := by
  simp only [reading,remainder_output l p hp,first_output l p hp,pushMinus,
    map_sub,collect_sub]
  rw [show collect (coeffMode l p) (fun j =>
        mode l k p j (coeffMode l p j • firstSlot l p (fun i => posSpin (u i)))) = _
      from mode_grouping l k p hp (firstSlot l p (fun i => posSpin (u i)))]
  have h := congrArg (fun v : Spin => v - w) (pos_neg w)
  dsimp only at h
  rw [sub_self] at h
  rw [←add_zero (collect (coeffMode l p) (modeError l k p u)),←h]
  unfold modeError
  rw [collect_sub]
  abel

include hp in
theorem error_at_center
    (h : ∀ j, j ≠ central l → filled k (aliasPoint l p j) (u j) = u j) :
    collect (coeffMode l p) (modeError l k p u) =
      coeffMode l p (central l) • modeError l k p u (central l) := by
  unfold collect
  apply Finset.sum_eq_single_of_mem (central l) (Finset.mem_univ _)
  intro j _ hj
  have he := (filled_graph k (nonprincipal_ne l p hp hj) (u j)).mp (h j hj)
  rw [modeError,mode,he,sub_self,smul_zero]

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.collect
#print axioms XuGap.MagneticGrid.SignedCell.collect_sub
#print axioms XuGap.MagneticGrid.SignedCell.pushPlus
#print axioms XuGap.MagneticGrid.SignedCell.pushMinus
#print axioms XuGap.MagneticGrid.SignedCell.firstSlot
#print axioms XuGap.MagneticGrid.SignedCell.remainderRow
#print axioms XuGap.MagneticGrid.SignedCell.reading
#print axioms XuGap.MagneticGrid.SignedCell.pushPlus_fixed
#print axioms XuGap.MagneticGrid.SignedCell.pushMinus_fixed
#print axioms XuGap.MagneticGrid.SignedCell.remainder_center
#print axioms XuGap.MagneticGrid.SignedCell.first_output
#print axioms XuGap.MagneticGrid.SignedCell.remainder_output
#print axioms XuGap.MagneticGrid.SignedCell.modeError
#print axioms XuGap.MagneticGrid.SignedCell.read_output
#print axioms XuGap.MagneticGrid.SignedCell.error_at_center

/-!
# Testing the remaining fine equation by the coarse occupied projection
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix InnerProductSpace
open XuGap.MagneticSpin947
open XuGap.ActualNativeQColor (SOp)
open XuGap.NativeSmoothBandRealDenom947
open XuGap.NativeActualSmoothBand947
open XuGap.NativeSmoothBandAlias947 XuGap.NativeSmoothBandAliasSum947
open XuGap.NativeSmoothBandVector947 XuGap.NativeSmoothBandSpin947
open XuGap.ActualNativeBandInvolution XuGap.ActualNativeBandSignHaar
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 150000

theorem pos_zero_neg {v : Spin} (h : posSpin v = 0) : negSpin v = v := by
  simpa only [h,zero_add] using pos_neg v

theorem slope_on_plus (r : Momentum) {v : Spin} (h : posSpin v = v) :
    posSpin (slope r v) = 0 := by simpa only [h] using slope_plus r v

theorem center_criterion (K : ℕ) (p : Momentum) (t : ℂ) (ht : t ≠ 0)
    (z d : Spin) (hz : posSpin z = z) (hd : posSpin d = 0) :
    filled K p (z+slope (smoothBandWidth K p) z + t • d) =
      z+slope (smoothBandWidth K p) z + t • d ↔ if p=0 then z=0 else d=0 := by
  have hs := slope_on_plus (smoothBandWidth K p) hz
  have hn : negSpin z = 0 := by simpa only [hz] using neg_pos_zero z
  have hp : posSpin (z+slope (smoothBandWidth K p) z + t • d)=z := by
    rw [map_add,map_add,map_smul,hd,hz,hs,smul_zero,add_zero,add_zero]
  split
  · rename_i he
    subst p
    rw [filled_origin,hp]
  · rename_i he
    rw [filled_graph K he,hp,map_add,map_add,map_smul,hn,pos_zero_neg hs,pos_zero_neg hd,zero_add,
      add_eq_left,smul_eq_zero,or_iff_right ht]

variable (l k : ℕ) (p : Momentum) (hp : ∀ i, |p i| ≤ Real.pi)
variable (u : Digit (oddSide l) → Spin) (w : Spin)

theorem modeError_zero (j : Digit (oddSide l)) : posSpin (modeError l k p u j) = 0 := by
  rw [modeError,map_sub,pos_neg_zero,mode,slope_plus,sub_zero]

include hp in
theorem complete_test
    (h : ∀ j, j ≠ central l → filled k (aliasPoint l p j) (u j) = u j) :
    filled (joinHalf l k) p (reading l k p (pushPlus l p u w) (pushMinus l p u w) - w) =
      reading l k p (pushPlus l p u w) (pushMinus l p u w) - w ↔
        filled k (aliasPoint l p (central l)) (u (central l)) = u (central l) := by
  have hz : posSpin (firstSlot l p (fun j => posSpin (u j))) =
      firstSlot l p (fun j => posSpin (u j)) := by rw [firstSlot,map_smul,pos_idem]
  rw [read_output l k p hp,error_at_center l k p hp u h,
    center_criterion _ _ _ (coeff_nonzero l p hp) _ _ hz (modeError_zero _ _ _ _ _)]
  split
  · rename_i he
    rw [(origin_iff l p).mpr he,filled_origin,firstSlot,smul_eq_zero,
      or_iff_right (inv_ne_zero (coeff_nonzero l p hp))]
  · rename_i he
    have hn := mt (origin_iff l p).mp he
    rw [filled_graph k hn,modeError,sub_eq_zero,mode]

include hp in
theorem complete_read
    (h : ∀ j, j ≠ central l → filled k (aliasPoint l p j) (u j) = u j)
    (hw : vacant (joinHalf l k) p w = w) :
    (∀ j, filled k (aliasPoint l p j) (u j) = u j) ↔
      vacant (joinHalf l k) p (reading l k p (pushPlus l p u w) (pushMinus l p u w)) = w := by
  have he := complete_test l k p hp u w h
  rw [filled_iff_vacant_zero,map_sub,hw,sub_eq_zero] at he
  refine ⟨fun ha => he.mpr (ha _),?_⟩
  intro hv j
  by_cases hj : j = central l
  · subst j
    exact he.mp hv
  exact h j hj

include hp in
theorem recovered_vacant
    (h : ∀ j, filled k (aliasPoint l p j) (u j) = u j)
    (hw : vacant (joinHalf l k) p w = w) :
    vacant (joinHalf l k) p (reading l k p (pushPlus l p u w) (pushMinus l p u w)) = w :=
  (complete_read l k p hp u w (fun j _ => h j) hw).mp h

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.pos_zero_neg
#print axioms XuGap.MagneticGrid.SignedCell.slope_on_plus
#print axioms XuGap.MagneticGrid.SignedCell.center_criterion
#print axioms XuGap.MagneticGrid.SignedCell.modeError_zero
#print axioms XuGap.MagneticGrid.SignedCell.complete_test
#print axioms XuGap.MagneticGrid.SignedCell.complete_read
#print axioms XuGap.MagneticGrid.SignedCell.recovered_vacant

/-!
# Reconstruction of the entire occupied fine spin and surjectivity
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix InnerProductSpace
open XuGap.MagneticSpin947
open XuGap.ActualNativeQColor (SOp)
open XuGap.NativeSmoothBandRealDenom947
open XuGap.NativeActualSmoothBand947
open XuGap.NativeSmoothBandAlias947 XuGap.NativeSmoothBandAliasSum947
open XuGap.NativeSmoothBandVector947 XuGap.NativeSmoothBandSpin947
open XuGap.ActualNativeBandInvolution XuGap.ActualNativeBandSignHaar
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 150000

def offMode (l k : ℕ) (p : Momentum) (h : Digit (oddSide l) → Spin) :=
  fun j => if j = central l then (0 : Spin) else mode l k p j (h j)

def closeRow {J : Type} [Fintype J] [DecidableEq J] (o : J) (t : J → ℂ)
    (g : Spin) (z : J → Spin) : J → Spin :=
  fun j => z j + if j=o then (t o)⁻¹ • (g - collect t z) else 0

theorem closeRow_collect {J : Type} [Fintype J] [DecidableEq J] (o : J) (t : J → ℂ)
    (ht : t o ≠ 0) (g : Spin) (z : J → Spin) : collect t (closeRow o t g z)=g := by
  let v := (t o)⁻¹ • (g - collect t z)
  have hs : ∑ j, t j • (if j=o then v else 0) = t o • v := by
    rw [Finset.sum_eq_single_of_mem o (Finset.mem_univ _) (fun j _ hj => by rw [if_neg hj,smul_zero]),
      if_pos rfl]
  change ∑ j, t j • (z j + if j=o then v else 0) = g
  simp only [smul_add,Finset.sum_add_distrib,hs]
  change collect t z + t o • ((t o)⁻¹ • (g - collect t z)) = g
  rw [smul_inv_smul₀ ht,add_sub_cancel]

theorem closeRow_fixed {J : Type} [Fintype J] [DecidableEq J] (o : J) (t : J → ℂ)
    (g : Spin) (z : J → Spin) (hg : posSpin g = 0) (hz : ∀ j, posSpin (z j)=0)
    (i : J) : posSpin (closeRow o t g z i) = 0 := by
  rw [closeRow,map_add,hz,zero_add]
  split
  · simp only [map_smul,map_sub,hg,collect,map_sum,hz,smul_zero,Finset.sum_const_zero,sub_zero]
  · exact map_zero _

theorem closeRow_unique {J : Type} [Fintype J] [DecidableEq J] (o : J) (t : J → ℂ)
    (ht : t o ≠ 0) {z z' : J → Spin} (h : ∀ j, j ≠ o → z j = z' j)
    (he : collect t z = collect t z') : z = z' := by
  have h0 : collect t (fun j => z j - z' j) = 0 := by rw [collect_sub,he,sub_self]
  simp only [collect] at h0
  rw [Finset.sum_eq_single_of_mem o (Finset.mem_univ _)
    (fun j _ hj => by rw [h j hj,sub_self,smul_zero]),
    smul_eq_zero,or_iff_right ht,sub_eq_zero] at h0
  funext j
  by_cases hj : j=o
  · rwa [hj]
  exact h j hj

variable (l k : ℕ) (p : Momentum) (hp : ∀ i, |p i| ≤ Real.pi)
variable (u : Digit (oddSide l) → Spin) (w : Spin)

include hp in
theorem solve_modes (f : Digit (oddSide l) → Spin) (g : Spin)
    (hf : ∀ j, posSpin (f j) = f j) (hg : negSpin g = g) :
    ∃ (u : Digit (oddSide l) → Spin) (w : Spin),
      (∀ j, filled k (aliasPoint l p j) (u j) = u j) ∧ vacant (joinHalf l k) p w = w ∧
      pushPlus l p u w = f ∧ pushMinus l p u w = g := by
  let w := vacant (joinHalf l k) p (reading l k p f g)
  let h := fun j => f j - coeffMode l p j • posSpin w
  let z := offMode l k p h
  let y := closeRow (central l) (coeffMode l p) (g-negSpin w) z
  let u := fun j => h j + y j
  have hw : vacant (joinHalf l k) p w = w := vacant_idem _ _ _
  have hh (j) : posSpin (h j) = h j := by
    unfold h
    rw [map_sub,hf,map_smul,pos_idem]
  have hz (j) : posSpin (z j) = 0 := by
    unfold z offMode
    split
    · exact map_zero _
    · exact slope_on_plus _ (hh _)
  have hg' : posSpin (g-negSpin w) = 0 := by
    have he := pos_neg_zero g
    rw [hg] at he
    rw [map_sub,he,pos_neg_zero,sub_zero]
  have hy (j) : posSpin (y j) = 0 := closeRow_fixed _ _ _ _ hg' hz j
  have hu (j) : posSpin (u j) = h j := by
    unfold u
    rw [map_add,hh,hy,add_zero]
  have hv (j) : negSpin (u j) = y j := by
    have he := pos_neg (u j)
    rw [hu] at he
    exact add_left_cancel (show h j + negSpin (u j) = h j + y j from he)
  have hx : pushPlus l p u w = f := by
    funext j
    rw [pushPlus,hu]
    exact sub_add_cancel _ _
  have hm : pushMinus l p u w = g := by
    simp only [pushMinus,hv]
    rw [show collect (coeffMode l p) y = g - negSpin w from
      closeRow_collect _ _ (coeff_nonzero l p hp) _ _,sub_add_cancel]
  have nonpr (j) (hj : j ≠ central l) : filled k (aliasPoint l p j) (u j) = u j := by
    rw [filled_graph k (nonprincipal_ne l p hp hj),hv,hu]
    unfold y closeRow z offMode
    rw [if_neg hj,if_neg hj,add_zero]
    rfl
  refine ⟨u,w,(complete_read l k p hp u w nonpr hw).mpr ?_,hw,hx,hm⟩
  rw [hx,hm]

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.offMode
#print axioms XuGap.MagneticGrid.SignedCell.closeRow
#print axioms XuGap.MagneticGrid.SignedCell.closeRow_collect
#print axioms XuGap.MagneticGrid.SignedCell.closeRow_fixed
#print axioms XuGap.MagneticGrid.SignedCell.closeRow_unique
#print axioms XuGap.MagneticGrid.SignedCell.solve_modes
