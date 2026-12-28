import XuGap.NativeSmoothBandGradient947
namespace XuGap.ActualNativeInverseSum
noncomputable section
open scoped BigOperators
open XuGap.NativeFourier947 XuGap.NativeSmoothBandGradient947 XuGap.NativeOverlapGradientSymbol947
open XuGap.NativeSmoothBandRealDenom947
abbrev R4 := Fin 4→ℤ
def radius (r:R4) : ℕ := Finset.univ.sup (fun i:Fin 4=>(r i).natAbs)
def box (n:ℕ) : Finset R4 := Fintype.piFinset (fun _:Fin 4=>Finset.Icc (-(n:ℤ)) (n:ℤ))

theorem radius_mem (r:R4) (n:ℕ) : r∈box n ↔ radius r≤n := by
  rw [box,Fintype.mem_piFinset,radius,Finset.sup_le_iff]
  constructor
  · intro h i hi
    have hh := Finset.mem_Icc.mp (h i)
    omega
  · intro h i
    have hh := h i (Finset.mem_univ i)
    apply Finset.mem_Icc.mpr
    omega

theorem box_card (n:ℕ) : (box n).card=(2*n+1)^4 := by
  unfold box
  rw [Fintype.card_piFinset]
  have h : (Finset.Icc (-(n:ℤ)) (n:ℤ)).card=2*n+1 := by
    rw [Int.card_Icc]
    omega
  simp [h]

theorem box_nested (n:ℕ) : box n⊆box (n+1) := fun r hr=>
  (radius_mem r (n+1)).mpr ((radius_mem r n).mp hr |>.trans (Nat.le_succ _))

theorem radius_zero (r:R4) : radius r=0 ↔ r=0 := by
  constructor
  · intro h
    funext i
    have hz := Finset.le_sup (f:=fun i:Fin 4=>(r i).natAbs) (Finset.mem_univ i)
    change (r i).natAbs≤radius r at hz
    rw [h] at hz
    simp only [Nat.le_zero] at hz
    exact Int.natAbs_eq_zero.mp hz
  · intro h; subst r; simp [radius]

def invRadius (r:R4) : ℝ := ((radius r:ℝ)^2)⁻¹
theorem invRadius_nonneg (r:R4) : 0 ≤ invRadius r := by unfold invRadius; positivity

theorem shell_card_bound (n:ℕ) : ((box (n+1) \ box n).card:ℝ)≤80*((n:ℝ)+1)^3 := by
  have h := Finset.card_sdiff (box_nested n)
  have hcard : ((box (n+1) \ box n).card:ℝ)=
      (2*((n:ℝ)+1)+1)^4-(2*(n:ℝ)+1)^4:=by
    rw [h,Nat.cast_sub (Finset.card_le_card (box_nested n))]
    rw [box_card,box_card]; push_cast; rfl
  rw [hcard]
  have he : 80*((n:ℝ)+1)^3-((2*((n:ℝ)+1)+1)^4-(2*(n:ℝ)+1)^4)=16*(n:ℝ)^3+48*(n:ℝ)^2+32*(n:ℝ) := by ring
  apply sub_nonneg.mp
  rw [he]
  positivity

theorem inverse_radius_box (n:ℕ) :
    ∑ r∈box n, invRadius r≤80*(n:ℝ)^2 := by
  induction n with
  | zero =>
    have h : box 0={0} := by
      ext r
      simp only [radius_mem,Nat.le_zero,radius_zero,Finset.mem_singleton]
    simp [h,invRadius,radius_zero]
  | succ n ih =>
    have hcard := shell_card_bound n
    have hShell (r:R4) (hr:r∈box (n+1) \ box n) : invRadius r=(((n:ℝ)+1)^2)⁻¹ := by
      have hh := Finset.mem_sdiff.mp hr
      have h1 := (radius_mem r (n+1)).mp hh.1
      have h2 : ¬radius r≤n := fun h=>(hh.2 ((radius_mem r n).mpr h))
      have hr' : radius r=n+1 := by omega
      simp [invRadius,hr',Nat.cast_succ]
    rw [←Finset.sum_sdiff (box_nested n)]
    have hSum : (∑ r∈box (n+1) \ box n,invRadius r)≤80*((n:ℝ)+1) := by
      rw [Finset.sum_congr rfl hShell,Finset.sum_const,nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq ?_
      field_simp; ring
    rw [Nat.cast_succ]
    nlinarith [ih,hSum,Nat.cast_nonneg (α:=ℝ) n]

#print axioms radius_mem
#print axioms box_card
#print axioms box_nested
#print axioms radius_zero
#print axioms shell_card_bound
#print axioms inverse_radius_box
variable {N:ℕ} [NeZero N]
def liftFreq (k:Site (N:=N)) : R4 := fun i=>(k i).valMinAbs

omit [NeZero N] in
theorem liftFreq_inj : Function.Injective (liftFreq (N:=N)) := by
  intro k l h
  funext i
  exact ZMod.injective_valMinAbs (congrFun h i)

theorem liftFreq_mem (k:Site (N:=N)) : liftFreq k∈box N := by
  apply (radius_mem _ _).mpr
  unfold radius
  rw [Finset.sup_le_iff]
  intro i hi
  exact (ZMod.natAbs_valMinAbs_le (k i)).trans (Nat.div_le_self _ _)

omit [NeZero N] in
theorem liftFreq_radius_pos (k:Site (N:=N)) (hk:k≠0) : 0<radius (liftFreq k) := by
  apply Nat.pos_of_ne_zero
  intro h
  apply hk
  have hh := (radius_zero _).mp h
  apply liftFreq_inj (N:=N)
  rw [show liftFreq (0:Site (N:=N))=0 by funext i; exact ZMod.valMinAbs_zero N]
  exact hh

theorem freq_comparison (k:Site (N:=N)) :
    16*(radius (liftFreq k):ℝ)^2≤(N:ℝ)^2*(2*wilsonT (centeredMomentum k)) := by
  have hN:0<(N:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup (Finset.univ:Finset (Fin 4)) Finset.univ_nonempty (fun j=>(liftFreq k j).natAbs)
  have hr : radius (liftFreq k)=(liftFreq k i).natAbs:=he
  have hn : 2*Real.pi*(radius (liftFreq k):ℝ)/(N:ℝ)≤‖centeredMomentum k‖ := by
    have hh := (pi_norm_le_iff_of_nonneg (norm_nonneg (centeredMomentum k))).mp le_rfl i
    rw [Real.norm_eq_abs] at hh
    convert hh using 1
    unfold centeredMomentum
    rw [abs_div,abs_of_pos hN,abs_mul,abs_of_nonneg (by positivity:0≤2*Real.pi),hr]
    congr 2
    simp [liftFreq,Int.cast_natAbs]
  have hlow := wilsonT_norm_lower (centeredMomentum k) (centeredMomentum_bound k)
  have hq := pow_le_pow_left₀ (show 0≤2*Real.pi*(radius (liftFreq k):ℝ)/(N:ℝ) by positivity) hn 2
  have hh : (2*(radius (liftFreq k):ℝ)/(N:ℝ))^2≤(‖centeredMomentum k‖/Real.pi)^2 := by
    have he : 2*(radius (liftFreq k):ℝ)/(N:ℝ)=(2*Real.pi*(radius (liftFreq k):ℝ)/(N:ℝ))/Real.pi := by field_simp; ring
    rw [he]
    exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hn Real.pi_pos.le) 2
  have hfinal : 4*(2*(radius (liftFreq k):ℝ)/(N:ℝ))^2≤2*wilsonT (centeredMomentum k):=by linarith
  have hh2 := mul_le_mul_of_nonneg_right hfinal (sq_nonneg (N:ℝ))
  convert hh2 using 1
  · field_simp; ring
  · ring

theorem freq_positive (k:Site (N:=N)) (hk:k≠0) :
    0<2*wilsonT (centeredMomentum k) := by
  have h:=freq_comparison k
  have hr : 0<(radius (liftFreq k):ℝ):=by exact_mod_cast liftFreq_radius_pos k hk
  by_contra! hneg
  have hb := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (N:ℝ)) hneg
  nlinarith [sq_pos_of_pos hr]

theorem inverse_energy_sum :
    ∑ k∈(Finset.univ:Finset (Site (N:=N))).erase 0,(2*wilsonT (centeredMomentum k))⁻¹≤5*(N:ℝ)^4 := by
  classical
  let S := (Finset.univ:Finset (Site (N:=N))).erase 0
  have hpt (k:Site (N:=N)) (hk:k∈S) :
      (2*wilsonT (centeredMomentum k))⁻¹≤((N:ℝ)^2/16)*invRadius (liftFreq k) := by
    have hr : 0<(radius (liftFreq k):ℝ):=by exact_mod_cast liftFreq_radius_pos k (Finset.ne_of_mem_erase hk)
    have hE := freq_positive k (Finset.ne_of_mem_erase hk)
    have h := freq_comparison k
    unfold invRadius
    rw [←div_eq_mul_inv,←one_div]
    apply (div_le_div_iff₀ hE (sq_pos_of_pos hr)).mpr
    linarith
  have hsum : ∑ k∈S,invRadius (liftFreq k)≤80*(N:ℝ)^2 := by
    rw [←Finset.sum_image (fun x hx y hy he=>liftFreq_inj he)]
    have hsub : S.image liftFreq⊆box N := by
      intro r hr
      obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp hr
      exact liftFreq_mem k
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun r _ _=>invRadius_nonneg r)).trans (inverse_radius_box N)
  calc
    _≤∑ k∈S,((N:ℝ)^2/16)*invRadius (liftFreq k):=Finset.sum_le_sum hpt
    _≤_:=by rw [←Finset.mul_sum]; exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring)

#print axioms liftFreq_inj
#print axioms liftFreq_mem
#print axioms liftFreq_radius_pos
#print axioms freq_comparison
#print axioms freq_positive
#print axioms inverse_energy_sum

end
end XuGap.ActualNativeInverseSum
