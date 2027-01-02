import ActualSameTagCred
/-! Exact same-tag quadratic coefficient root price, with factor two.
Candidate; native compilation pending. -/
set_option autoImplicit false
noncomputable section
namespace YM.CF.Haro.Charged
open Function Filter Metric Fir Lattice Laurent Next.Free Bloch Finset Lat Stationary Rush Cube Scroll SU Drapes Fir Peaks Dial Paige Brace Vault Fock Tulip Font Spire Nacre Ember Pec
open scoped Topology ContDiff BigOperators InnerProductSpace ComplexConjugate NNReal ENNReal Matrix Matrix.Norms.L2Operator Kronecker MatrixOrder Classical
open Tap Hake Urn Yaw Levier Proa Rill Branch Laic Skye Precision Jet Scree
open YM.CF.Haro
variable {n:Side}{P:RG.BudgetPoint}{h v:ℝ}
variable (X:Hub n)(F:InkD n)(b:Bool)
variable (k:Finset (Dwell n)→ℝ)(hk:∀ z,0≤k z)(p:BedP P 1 F X k)
def sameTray (i j:Single n):Finset (Dwell n):={(b,i),(b,j)}
lemma sameTray_swap (i j:Single n):sameTray b i j=sameTray b j i:=by ext z; simp [sameTray,or_comm]
lemma samePair_diag (i:Single n):samePair b (F 1) i i=0:=by simp [samePair,port_eq]
lemma samePair_swap (i j:Single n):samePair b (F 1) i j= -samePair b (F 1) j i:=ort _ _ _
lemma sameTray_injOn:
    Set.InjOn (fun z:Single n×Single n=>sameTray b z.1 z.2) {z|z.1<z.2}:=by
  rintro ⟨a,c⟩ ha ⟨d,e⟩ hb H
  change a<c at ha
  change d<e at hb
  have had:a=d∨a=e:=by
    have h:(b,a)∈sameTray b d e:=H ▸ (by simp [sameTray])
    simpa [sameTray] using h
  have hcd:c=d∨c=e:=by
    have h:(b,c)∈sameTray b d e:=H ▸ (by simp [sameTray])
    simpa [sameTray] using h
  rcases had with rfl|rfl <;> rcases hcd with rfl|rfl <;> first|rfl|omega

lemma sameBound (i j:Single n):
    ‖samePair b (F 1) i j‖≤ k (sameTray b i j):=by
  by_cases hij:i=j
  · subst j
    rw [samePair_diag,norm_zero]
    exact hk _
  have hh:=Prism.sig0 (p (ping_f P _) (sameTray b i j))
  unfold samePair
  rw [Matrix.of_apply,port_eq,if_neg (by simpa),norm_mul]
  change ‖parity (b,i) {(b,j)}‖*‖crumb (F 1).val (sameTray b i j)‖≤_
  simpa [parity] using hh
lemma sameGeom(i j:Single n):
    perk P.power i j≤(2:ℝ)^P.power*(1+(endL X.val.1 (sameTray b i j):ℝ))^P.power:=by
  let z:=sameTray b i j
  let x:=X.val.1
  let W:=endL x z
  have hh(a:Dwell n)(ha:a∈z):separation x (place_x a.2)≤W:=
    Finset.le_sup (f:=fun i:Dwell n=>separation X.val.1 (node i.2.1.1)) ha
  have hT:separation (place_x i) (place_x j)≤W+W:=by
    refine (separation_triangle ..).trans (add_le_add ?_ (hh (b,j) (by simp [z,sameTray])))
    rw [separation_comm _ x]
    exact hh (b,i) (by simp [z,sameTray])
  rw [←mul_pow]
  unfold perk
  apply pow_le_pow_left₀ (by positivity)
  have hC:(separation (place_x i) (place_x j):ℝ)≤W+W:=by exact_mod_cast hT
  change _≤2*(1+(W:ℝ))
  linarith
-- A matrix row before half wedge pays two ordered pairs for one mask.
include hk p
lemma sameShade (hh:0<h)(hv:∑ z:Finset (Dwell n),sheet (P:=P) k h X.val.1 z≤v):
    (∑ i:Single n,rakeV (samePair b (F 1)) P.power i)≤
      (2:ℝ)^(P.power+1)*v/h^2:=by
  let T:= (univ:Finset (Single n×Single n)).filter fun z=>z.1<z.2
  let C(i j:Single n):ℝ:=perk P.power i j*‖samePair b (F 1) i j‖*h^2
  have hC(i j):C i j=C j i:=by
    unfold C perk
    rw [separation_comm,samePair_swap,norm_neg]
  have hz(i):C i i=0:=by simp [C,samePair_diag]
  have hsum:(∑ i:Single n,∑ j:Single n,C i j)=2*∑ z∈T,C z.1 z.2:=by
    -- Split the finite square into strict upper triangle, diagonal and lower.
    rw [←Fintype.sum_prod_type]
    let L:Finset (Single n×Single n):=univ.filter fun z=>z.2<z.1
    let D:Finset (Single n×Single n):=univ.filter fun z=>z.1=z.2
    have hp:(univ:Finset (Single n×Single n))=T∪L∪D:=by
      ext z; simp [T,L,D]; omega
    rw [hp,sum_union,sum_union]
    have hd:∑ z∈D,C z.1 z.2=0:=sum_eq_zero fun z hz'=>by
      obtain ⟨_,h⟩:=mem_filter.mp hz'
      rw [h,hz]
    rw [hd,add_zero]
    have hl:L=T.image Prod.swap:=by
      ext z; simp [L,T]; constructor
      · intro h; exact ⟨z.swap,h,by simp⟩
      · rintro ⟨z,h,rfl⟩;exact h
    rw [hl,sum_image (Equiv.prodComm _ _).injective.injOn]
    simp_rw [Prod.fst_swap,Prod.snd_swap,←hC]
    ring
    · exact disjoint_left.mpr fun z hzT hzL=>by have h₁: z.1<z.2:=(mem_filter.mp hzT).2;have h₂: z.2<z.1:=(mem_filter.mp hzL).2;omega
    · exact disjoint_left.mpr fun z hzTL hzD=>by
        have h₁:z.1=z.2:=(mem_filter.mp hzD).2
        rcases mem_union.mp hzTL with h₂|h₂ <;> have h₃:=(mem_filter.mp h₂).2 <;> omega
  have hb(z)(hz:z∈T):C z.1 z.2≤(2:ℝ)^P.power*
        sheet (P:=P) k h X.val.1 (sameTray b z.1 z.2):=by
    have hne:z.1≠z.2:=ne_of_lt (mem_filter.mp hz).2
    refine (mul_le_mul_of_nonneg_right (mul_le_mul (sameGeom X b z.1 z.2)
        (sameBound X F b k hk p z.1 z.2) (norm_nonneg _) (by positivity)) (sq_nonneg _)).trans_eq ?_
    unfold sheet Scree.tariff
    rw [show (sameTray b z.1 z.2).card=2 from by simp [sameTray,hne]]
    ring
  apply (le_div_iff₀ (by positivity)).mpr
  simp_rw [rakeV,paidX,Finset.sum_mul]
  change (∑ i:Single n,∑ j:Single n,C i j)≤_
  rw [hsum,pow_succ]
  calc
    _ ≤ 2*∑ z∈T,(2:ℝ)^P.power*sheet (P:=P) k h X.val.1 (sameTray b z.1 z.2):=
      mul_le_mul_of_nonneg_left (sum_le_sum hb) (by positivity)
    _ = 2*(2:ℝ)^P.power*(∑ z∈T.image (fun z=>sameTray b z.1 z.2),sheet (P:=P) k h X.val.1 z):=by
      rw [sum_image]
      · rw [Finset.mul_sum];ring
      · exact fun x hx y hy h=>sameTray_injOn b ((mem_filter.mp hx).2) ((mem_filter.mp hy).2) h
    _ ≤ _:=by
      rw [mul_comm (2:ℝ)^P.power 2]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun z _ _=>by unfold sheet;positivity)).trans hv
end YM.CF.Haro.Charged
