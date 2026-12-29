import XuGap.ActualStationaryCountableNative948
import XuGap.NativeStationaryGraphHistory947

/-! A countable original degree-one/two stationary history is bounded
uniformly before its native read. The actual projected real graph is
unchanged by the prescribed spin average, including the exact inverse. -/
noncomputable section
namespace XuGap.ActualStationaryHistoryRead948
open scoped Matrix BigOperators
open Matrix
open XuGap.ActualStationaryCountableNative948 XuGap.ActualStationaryGraphReality948
open XuGap.ActualNativeStationaryGraph XuGap.ActualMagneticGraphBound
open XuGap.ActualNativePhysicalSignMatrix XuGap.ActualNativePhysicalSignJ
open XuGap.ActualNativeQuaternionicMatrix XuGap.ActualMagneticGraphProjector
open XuGap.ActualMagneticGraphClosure XuGap.ActualNativeTorusWeight XuGap.ActualNativePhysicalSignDefect
open XuGap.NativeStationaryGraphHistory947
variable {n : ℕ} [NeZero n] {Λ : Type*} {a g : ℝ} {G : M n}

omit [NeZero n] in
theorem sign_norm (i : FullIndex n) : ‖jSign i‖ = 1 := by
  unfold jSign ActualNativeBandSpinReality.spinSign
  split <;> norm_num

theorem average_norm (i j : FullIndex n) :
    ‖spinAverage G i j‖ ≤ (‖G i j‖+‖G (jRev i) (jRev j)‖)/2 := by
  rw [average_entries,norm_div,show ‖(2:ℂ)‖ = 2 from by norm_num]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact (norm_add_le _ _).trans_eq (by simp [norm_mul,sign_norm])

def revSlots (n : ℕ) : Equiv.Perm (FullIndex n) where
  toFun := jRev
  invFun := jRev
  left_inv := jRev_rev
  right_inv := jRev_rev

theorem average_row (ha : 0 ≤ a) (r : rowBound (stationaryWeight n a) G g) :
    rowBound (stationaryWeight n a) (spinAverage G) g := by
  intro i
  have e := Equiv.sum_comp (revSlots n)
    (fun j => stationaryWeight n a (jRev i) j * ‖G (jRev i) j‖)
  calc
    _ ≤ ∑ j, (stationaryWeight n a i j * ‖G i j‖ +
        stationaryWeight n a (jRev i) (jRev j) * ‖G (jRev i) (jRev j)‖)/2 := by
      refine Finset.sum_le_sum (fun j _ => ?_)
      refine (mul_le_mul_of_nonneg_left (average_norm (G:=G) i j)
        (zero_le_one.trans (torusWeight_ge n a ha i.1 j.1))).trans_eq ?_
      change stationaryWeight n a i j * _ = _
      rw [←show stationaryWeight n a i j = stationaryWeight n a (jRev i) (jRev j) from rfl,
        ←mul_div_assoc,mul_add]
    _ ≤ g := by
      rw [←Finset.sum_div,Finset.sum_add_distrib]
      have b : ∑ j, stationaryWeight n a (jRev i) (jRev j) * ‖G (jRev i) (jRev j)‖ ≤ g :=
        e.trans_le (r (jRev i))
      linarith only [b,r i]

theorem average_col (ha : 0 ≤ a) (r : colBound (stationaryWeight n a) G g) :
    colBound (stationaryWeight n a) (spinAverage G) g := by
  intro j
  have e := Equiv.sum_comp (revSlots n)
    (fun i => stationaryWeight n a i (jRev j) * ‖G i (jRev j)‖)
  calc
    _ ≤ ∑ i, (stationaryWeight n a i j * ‖G i j‖ +
        stationaryWeight n a (jRev i) (jRev j) * ‖G (jRev i) (jRev j)‖)/2 := by
      refine Finset.sum_le_sum (fun i _ => ?_)
      refine (mul_le_mul_of_nonneg_left (average_norm (G:=G) i j)
        (zero_le_one.trans (torusWeight_ge n a ha i.1 j.1))).trans_eq ?_
      change stationaryWeight n a i j * _ = _
      rw [←show stationaryWeight n a i j = stationaryWeight n a (jRev i) (jRev j) from rfl,
        ←mul_div_assoc,mul_add]
    _ ≤ g := by
      rw [←Finset.sum_div,Finset.sum_add_distrib]
      have b : ∑ i, stationaryWeight n a (jRev i) (jRev j) * ‖G (jRev i) (jRev j)‖ ≤ g :=
        e.trans_le (r (jRev j))
      linarith only [b,r j]

theorem average_real (G : M n) : jReal (jMatrix n) (spinAverage G) := by
  unfold jReal
  ext i j
  rw [mul_jMatrix_apply,jMatrix_apply_mul]
  simp only [Matrix.map_apply,average_entries,jRev_rev,sign_rev,star_div₀,star_add,
    StarMul.star_mul,star_star,star_neg,star_ofNat]
  have sr (u : FullIndex n) : star (jSign u)=jSign u := by simp [jSign]
  simp only [sr]
  linear_combination (G i (jRev j)*jSign j/2) * sign_sq i +
    (jSign i*star (G (jRev i) j)/2) * sign_sq j

theorem wind_square (ha : 0 < a) : Real.exp (-a*n) ≤ (4/a^2)*(n:ℝ)⁻¹^2 := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have h : a*n/2 ≤ Real.exp (a*n/2) := by linarith only [Real.add_one_le_exp (a*n/2)]
  have p : (a*n/2)^2 ≤ Real.exp (a*n) := by
    have b := pow_le_pow_left₀ (by positivity : 0 ≤ a*n/2) h 2
    rwa [sq (Real.exp _),←Real.exp_add,add_halves] at b
  rw [neg_mul,Real.exp_neg]
  have e := one_div_le_one_div_of_le (by positivity : 0 < (a*n/2)^2) p
  rw [one_div] at e
  exact e.trans_eq (by field_simp; ring)

/-- The same price as the native finite rows receiver, now for the
actual countable sum and its preserved projected graph. -/
theorem read_at_cutoff {A C : ℝ} (r : NativeRows n Λ A a (C*(n:ℝ)⁻¹^2) 1)
    (ha : 0 < a) (hA : 0 ≤ A) (hC : 0 ≤ C) (hsmall : C*(n:ℝ)⁻¹^2 ≤ 1)
    (H : M n) (hH : jReal (jMatrix n) H) (hG : jReal (jMatrix n) (graphC H r.raw)) :
    let G' := spinAverage r.raw
    let price := A*(C+4/(a/2)^2)
    jReal (jMatrix n) G' ∧
    rowBound (stationaryWeight n (rootRate a)) G' (price*(n:ℝ)⁻¹^2) ∧
    colBound (stationaryWeight n (rootRate a)) G' (price*(n:ℝ)⁻¹^2) ∧
    graphC H G' = graphC H r.raw ∧
    graphF H (graphC H G') = graphF H (graphC H r.raw) := by
  have ⟨rw,cw⟩ := r.raw_bound ha (by positivity) hsmall le_rfl
  have w := wind_square (n:=n) (a:=a/2) (by positivity)
  have b : A*(C*(n:ℝ)⁻¹^2+(1:ℝ)^2*Real.exp (-(a/2)*n)) ≤
      (A*(C+4/(a/2)^2))*(n:ℝ)⁻¹^2 := by
    simpa only [one_pow,one_mul] using
      (mul_le_mul_of_nonneg_left (add_le_add_left w (C*(n:ℝ)⁻¹^2)) hA).trans_eq (by ring)
  have e := average_graph H r.raw hH hG
  exact ⟨average_real _,fun i => (average_row (rootRate_nonneg ha) rw i).trans b,
    fun j => (average_col (rootRate_nonneg ha) cw j).trans b,e,congrArg (graphF H) e⟩

end XuGap.ActualStationaryHistoryRead948
end

#print axioms XuGap.ActualStationaryHistoryRead948.average_real
#print axioms XuGap.ActualStationaryHistoryRead948.average_row
#print axioms XuGap.ActualStationaryHistoryRead948.average_col
#print axioms XuGap.ActualStationaryHistoryRead948.wind_square
#print axioms XuGap.ActualStationaryHistoryRead948.read_at_cutoff
