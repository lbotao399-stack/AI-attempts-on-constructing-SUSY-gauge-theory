import YM.CF.Mint.Nove
import YM.CF.Toron.Steady

/-!
# The share of the good fields along a sequence of tori

Two facts used in every volume regime: errors that vanish faster than any power of the side are
eventually below the share, and the good fields eventually carry an eighth of the weight.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 24000
noncomputable section
namespace YM.CF.Mint
open Function NormedSpace Filter Finset Graph Lattice Laurent Wilson Analysis Pressure Tulip Lat Cube SU Emu Rush Scree Graph RG Scroll Peaks Drapes Cascade Vault Sods Spire Paige Nova Girt Skye Kea Ember
open scoped Topology ContDiff InnerProductSpace BigOperators Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
variable {x : ℕ→ℝ} {N : ℕ→Side}

lemma under_share {A : ℕ→ℝ} {b l : ℝ} (hN : Tendsto (eur N) atTop atTop) (hA : Aqua (eur N) A) (hb : 0 < b) :
    ∀ᶠ i in atTop,A i ≤ goodShare b l (N i)/4 := by
  obtain ⟨m,hm⟩ := exists_nat_ge l
  have h1 := (hA (12*m)).eventually (ge_mem_nhds (show 0 < b/(32*2^m) by positivity))
  filter_upwards [h1] with i h
  have n0 : (0:ℝ) < eur N i := nPos (N i)
  have n1 : (1:ℝ) ≤ eur N i := by unfold eur; exact_mod_cast (N i).property
  have y0 : 0 < (eur N i^12)⁻¹/2 := by positivity
  have y1 : (eur N i^12)⁻¹/2 ≤ 1 := by
    have := inv_le_one_of_one_le₀ (one_le_pow₀ (n:=12) n1); linarith
  have h2 : ((eur N i^12)⁻¹/2)^m ≤ ((eur N i^12)⁻¹/2)^l := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_ge y0 y1 hm
  have h3 : A i ≤ b*((eur N i^12)⁻¹/2)^m/32 := by
    have e : b*((eur N i^12)⁻¹/2)^m/32=(b/(32*2^m))/eur N i^(12*m) := by
      rw [div_pow,inv_pow,← pow_mul]; field_simp
    rw [e,le_div_iff₀ (by positivity),mul_comm]; exact h
  refine h3.trans ?_
  have h4 := mul_le_mul_of_nonneg_left h2 hb.le
  unfold goodShare; change _ ≤ b*((eur N i^12)⁻¹/2)^l/8/4
  linarith

/-- The share of the good fields falls no faster than a power of the side. -/
lemma share_inv {b : ℝ} (l : ℝ) (hb : 0 < b) : ∃ C : ℝ,1 ≤ C ∧ ∃ M : ℕ,∀ N : Side,(goodShare b l N)⁻¹ ≤ C*(N.val:ℝ)^M := by
 obtain ⟨m,hm⟩ := exists_nat_ge l
 refine ⟨max 1 (8*2^m/b),le_max_left _ _,12*m,fun N => ?_⟩
 have n1 : (1:ℝ) ≤ N.val := by exact_mod_cast N.property
 have y0 : 0 < ((N.val:ℝ)^12)⁻¹/2 := by positivity
 have y1 : ((N.val:ℝ)^12)⁻¹/2 ≤ 1 := by
  have := inv_le_one_of_one_le₀ (one_le_pow₀ (n:=12) n1); linarith
 have h2 : (((N.val:ℝ)^12)⁻¹/2)^m ≤ (((N.val:ℝ)^12)⁻¹/2)^l := by
  rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_ge y0 y1 hm
 have h3 : b*(((N.val:ℝ)^12)⁻¹/2)^m/8 ≤ goodShare b l N := by
  unfold goodShare; have := mul_le_mul_of_nonneg_left h2 hb.le; linarith
 calc _ ≤ (b*(((N.val:ℝ)^12)⁻¹/2)^m/8)⁻¹ := inv_anti₀ (by positivity) h3
  _ = 8*2^m/b*(N.val:ℝ)^(12*m) := by rw [div_pow,inv_pow,← pow_mul]; field_simp
  _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- The logarithm of the share costs at most a constant per unit of volume. -/
lemma share_log {b l : ℝ} (hb : 0 < b) (hl : 0 ≤ l) : ∃ K : ℝ,0 < K ∧ ∀ N : Side,|Real.log (goodShare b l N/4)| ≤ K*(N.val:ℝ)^4 := by
  obtain ⟨C,hC,M,H⟩ := share_inv l hb
  refine ⟨Real.log (4*C)+M+|Real.log b|+1,by have := Real.log_nonneg (show 1 ≤ 4*C by linarith); positivity,fun N => ?_⟩
  have n1 : (1:ℝ) ≤ N.val := by exact_mod_cast N.property
  have n0 : (0:ℝ) < N.val := by linarith
  have h4 : (1:ℝ) ≤ (N.val:ℝ)^4 := one_le_pow₀ n1
  have h5 : (N.val:ℝ) ≤ (N.val:ℝ)^4 := le_self_pow₀ n1 (by norm_num)
  have s0 := goodShare_pos (l:=l) hb N
  have c0 := Real.log_nonneg (show 1 ≤ 4*C by linarith)
  have b0 := abs_nonneg (Real.log b)
  have up : -Real.log (goodShare b l N/4) ≤ Real.log (4*C)+M*N.val := by
    rw [← Real.log_inv]
    have k2 : (goodShare b l N/4)⁻¹ ≤ 4*C*(N.val:ℝ)^M := by
      have := H N; calc _ = 4*(goodShare b l N)⁻¹ := by field_simp
        _ ≤ _ := by linarith
    refine (Real.log_le_log (by positivity) k2).trans ?_
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow]
    have := Real.log_le_self n0.le
    gcongr
  have lo : Real.log (goodShare b l N/4) ≤ |Real.log b| := by
    refine (Real.log_le_log (by positivity) (show goodShare b l N/4 ≤ b from ?_)).trans (le_abs_self _)
    have y1 : ((N.val:ℝ)^12)⁻¹/2 ≤ 1 := by
      have := inv_le_one_of_one_le₀ (one_le_pow₀ (n:=12) n1); linarith
    have := Real.rpow_le_one (z:=l) (by positivity : 0 ≤ ((N.val:ℝ)^12)⁻¹/2) y1 hl
    have := mul_le_mul_of_nonneg_left this hb.le
    unfold goodShare; linarith
  have k : Real.log (4*C)+M*N.val+|Real.log b| ≤ (Real.log (4*C)+M+|Real.log b|+1)*(N.val:ℝ)^4 := by
    have a1 := mul_le_mul_of_nonneg_left h4 c0
    have a2 := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg (α:=ℝ) M)
    have a3 := mul_le_mul_of_nonneg_left h4 b0
    linarith
  have m0 : (0:ℝ) ≤ M*N.val := by positivity
  exact abs_le.mpr ⟨by linarith,by linarith⟩

namespace Roe
variable {r a e K b' v C' l s':ℝ}{J B:Side}{O:Odd J.val}{j k:ℕ}{Y:Pricing j J O (Thread j)}{P:Grasp Y B e}{hP:Pearl P}
local notation "NP"=> (fun i=> mid (N i) B)

/-- Small plaquettes put a field close to a flat background, closer than any power of the side. -/
lemma cooling (D:Pic.Span hP K b' v C' l s' k) {I:∀ i,GramM (mid (N i) B)} (hN : Tendsto (eur NP) atTop atTop) (hA : Aqua (eur NP) (tame x))
    (h0 : ∀ᶠ i in atTop,0 < tame x i) (hI : ∀ᶠ i in atTop,(I i).p.threshold=tame x i) :
    ∃ T:ℕ→ℝ,Aqua (eur NP) T ∧ ∀ᶠ i in atTop,CoolR D (N i) (T i) (I i).p.threshold := by
  obtain ⟨u,b,t,p,Q'⟩ := manyK (B:=B)
  set E := eur NP
  have dm : ∀ i,((Domain (N i) B).val:ℝ)=E i*2 := fun i => by
    unfold E eur; norm_num [Domain,mid,CSide]
  let y(i:ℕ) := ((Domain (N i) B).val:ℝ)^2*tame x i*b⁻¹
  have hd : Gray E (fun i => ((Domain (N i) B).val:ℝ)) :=
    ((Gray.arg hN).mul (Gray.coef hN 2)).eqK (Eventually.of_forall fun i => (dm i).symm)
  have hy : Aqua E y := (hA.fed (hd.powG hN 2) hN).pays (Gray.coef hN b⁻¹) hN
  have hz : ∀ᶠ i in atTop,0 < y i := h0.mono fun i h => by
    have : (0:ℝ) < (Domain (N i) B).val := nPos _
    unfold y; positivity
  obtain ⟨e,A⟩ := rootA hN hy hz t
  set T := fun i => y i ^ ((u:ℝ)⁻¹)
  have hduty : Aqua E (fun i => duty (E i) (T i) C' 0) := by
    unfold duty; simp only [zero_mul,add_zero]
    exact A.fed ((Gray.coef hN C').mul ((Gray.arg hN).powG hN 10)) hN
  have hr := (A 13).eventually (ge_mem_nhds (show (0:ℝ) < 1/8 by norm_num))
  refine ⟨T,A,?_⟩
  filter_upwards [hN.eventually_ge_atTop k,e,A.shrinks.eventually (ge_mem_nhds one_pos),(A 10).eventually (ge_mem_nhds (lt_min D.xP one_pos)),
    under_share (l:=l) hN hduty D.pos,hr,hI,h0] with i hi ⟨v,e⟩ t x a hr w u'
  have n0 : 0 < E i := nPos _
  refine ⟨v,t,Nat.cast_le.mp hi,x,?_,?_,fun U g => ?_⟩
  · have := goodShare_pos (l:=l) D.pos (mid (N i) B)
    exact le_trans a (by change _/4 ≤ goodShare b' l (mid (N i) B)/2; linarith)
  · rw [dm]; change _ ≤ (E i^12)⁻¹/4
    rw [show (E i^12)⁻¹/4=1/4/E i^12 by field_simp,le_div_iff₀ (by positivity)]
    linarith [show E i*2*T i*E i^12=2*(E i^13*T i) by ring]
  · apply Q' _ U (I i).p.threshold (T i) ((I i).p.threshold_pos) g v t
    rw [show T i^_=_ from e,w]; unfold y; rw [mul_comm b,inv_mul_cancel_right₀ p.ne']

end Roe

open Fixed.Extensive Toron in
/-- `steady` when the side is so small that `N⁴` is negligible against the suppression. -/
lemma fair_run {β Λ : ℕ→ℝ} {w γ σ C : ℝ} (P : RangeH x β (1/2) 2) (hw : 0 < w) (hC : 0 ≤ C)
    (hN : Tendsto (eur N) atTop atTop) (hl : ∀ᶠ i in atTop,lum x i ≤ eur N i) (hA : Aqua (eur N) (tame x))
    (hs : Tendsto (fun i => eur N i^4/vast x i) atTop (𝓝 0)) (hΛ : Gray (lum x) Λ) :
    ∀ᶠ i in atTop,∀ R : GramM (N i),R.beta=β i → R.p.threshold=tame x i → Ward R → R.path.Bounds R.funds σ C (Λ i) →
      w ≤ R.funds.linear → R.funds.direct ≤ γ → Graph.Fair R := by
  obtain ⟨T,hT,salt⟩ := Fixed.Extensive.salt_pay group (saltBudget w) (div_pos hw (by norm_num))
  obtain ⟨K,hK,hp⟩ := price_le (T:=T) (k:=saltBudget w) (h:=γ) (C:=C)
  have hx := tc P.rank
  have ht := damp P.rank
  have h2 : Tendsto (fun i => Λ i*tame x i^2) atTop (𝓝 0) := by
    simpa [sq] using ((ht.pays (Gray.thin hx ht.shrinks) hx).fed hΛ hx).shrinks
  have h3 : Tendsto (fun i => Fixed.Extensive.tariff (β i) (tame x i) C 0+Λ i*tame x i^2) atTop (𝓝 0) := by
    simpa using (income C 0 P).add h2
  refine steady P hw hC hN hl hA hT salt ?_ ?_
  · filter_upwards [hl,(hs.const_mul K).eventually (ge_mem_nhds (show K*0 < w/16 by rw [mul_zero]; positivity)),P.infl] with i h1 h4 h5
    refine (hp (N i) (x i) h1).trans ?_
    rw [← mul_div_assoc] at h4
    exact (div_le_iff₀ h5.2.2.2).1 h4
  · filter_upwards [h3.eventually (ge_mem_nhds one_pos)] with i h
    unfold Fixed.Extensive.tariff at h ⊢; linarith

/-- The conditions 1/2 ≤ c and b ≤ 2 only fix one interval for `β/x`. -/
lemma RangeH.widen {β : ℕ→ℝ} {c b : ℝ} (P : RangeH x β c b) (h : 1/2 ≤ c ∧ b ≤ 2) : RangeH x β (1/2) 2 :=
  ⟨by norm_num,by norm_num,P.rank,(P.bound.and (P.rank.eventually_ge_atTop 0)).mono fun i t =>
    ⟨(mul_le_mul_of_nonneg_right h.1 t.2).trans t.1.1,t.1.2.trans (mul_le_mul_of_nonneg_right h.2 t.2)⟩⟩

namespace Roe
variable {r a e K b' v C' l s' h C μ L' w γ c b:ℝ}{J B:Side}{O:Odd J.val}{j k:ℕ}{Y:Pricing j J O (Thread j)}{P:Grasp Y B e}{hP:Pearl P}
variable {V θ L : ℕ→ℝ} (D:Pic.Span hP K b' v C' l s' k) {I:∀ i,GramM (mid (N i) B)} (Z:WindS B N x h C r μ L' w γ c b V θ L I)
include Z

/-- `WindS` with the side at least `log x`, which makes `WindS.fair` automatic. -/
structure Track (B:Side)(N:ℕ→Side)(x:ℕ→ℝ)(h C r μ L' w γ c b:ℝ)(v η Y:ℕ→ℝ)(S:∀ i,GramM (mid (N i) B)): Prop where
  path:RangeH x (fun i=>(S i).beta) c b
  near:1/2 ≤ c ∧ b ≤ 2
  slow:∀ᶠ i in atTop,lum x i ≤ eur (fun i=>mid (N i) B) i
  vol:Gray (lum x) (eur (fun i=>mid (N i) B))
  tend:Tendsto (eur (fun i=>mid (N i) B)) atTop atTop
  loc:Aqua (eur (fun i=>mid (N i) B)) v
  dark:Gray (lum x) η
  herb:Gray (lum x) Y
  bold:1 ≤ h
  wind:0 < r
  size:0 ≤ C
  clip:0 < w
  row:0 ≤ L'
  support:∀ᶠ i in atTop, let W:=S i; let T:= W.p
               T.threshold=tame x i ∧ Ledger h (v i) (η i) r C W ∧ W.path.Bounds W.funds μ L' (Y i)∧ w≤ W.funds.linear ∧W.funds.direct ≤γ∧ 0≤v i

omit Z in
lemma Track.toWindS (Z:Track B N x h C r μ L' w γ c b V θ L I) : WindS B N x h C r μ L' w γ c b V θ L I := by
  refine ⟨Z.path,?_,Z.vol,Z.tend,Z.loc,Z.dark,Z.herb,Z.bold,Z.wind,Z.size,Z.clip,Z.row,Z.support⟩
  have hx := tc Z.path.rank
  have hs : Tendsto (fun i => eur (fun i=>mid (N i) B) i^4/vast x i) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv] using ((frost Z.path.rank).fed (Z.vol.powG hx 4) hx).shrinks
  filter_upwards [fair_run (γ:=γ) (σ:=μ) (Z.path.widen Z.near) Z.clip Z.row Z.tend Z.slow ((damp Z.path.rank).through hx Z.vol) hs Z.herb,
    Z.support] with i q ⟨t,J,b,w1,g,_⟩
  exact q (I i) rfl t (bonB J b) b w1 g

include D in
lemma caesar : ∃ T:ℕ→ℝ,Aqua (eur (fun i=>mid (N i) B)) T ∧ ∀ᶠ i in atTop,CoolR D (N i) (T i) (I i).p.threshold :=
  cooling D Z.tend ((damp Z.path.rank).through (tc Z.path.rank) Z.vol) (Z.path.infl.mono fun _ h => h.2.2.1) (Z.support.mono fun _ h => h.1)
end Roe
end YM.CF.Mint
end
