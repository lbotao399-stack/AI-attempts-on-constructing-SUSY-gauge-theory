import XuGap.SlabCharges

/-!
# The fixed positive-transfer tail on every vector

The finite sums telescope on the original smooth charge. No
uncompressed point field or unbounded operator norm enters the limit.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)


variable (i : TripleIndex → ι) (j : HookIdx) {e b d r K : ℝ} {m : ℕ}

def ContinuumSector.chargePieces (e b d r : ℝ) (n : ℕ) :=
  X.highCharge i j (slabEdge e b n) (2^(n+1)*e) d r

theorem ContinuumSector.piece_bound
    (w : DyadicGrowth (fun p => originOp (X.fields.form (i p))) K m)
    (hd : 0 ≤ d) (hdb : d < b) (hbe : b ≤ e) (he : e ≤ 1) (r : ℝ) (n : ℕ) :
    ChargeBlock (chargeCost j) r (K*e^5*(2^n)^m) ((b-d)*2^n)
      (X.chargePieces i j e b d r n) := by
  obtain ⟨ha,hb,hg⟩ := slabEdge_range hd hdb hbe n
  exact X.high_charge_block i j hd ha hb hg
    (w.2 e ((hd.trans_lt hdb).trans_le hbe) he n)

theorem ContinuumSector.pieces_sum (hd : 0 ≤ d) (hdb : d < b) (hbe : b ≤ e)
    (hr : 0 < r) (v : H) (n : ℕ) :
    ∑ k ∈ Finset.range n, X.chargePieces i j e b d r k v =
      S.cut (slabEdge e b n) (X.fields.localCharge i j r ((S.input d).includeBand v)) -
        S.cut b (X.fields.localCharge i j r ((S.input d).includeBand v)) := by
  induction n with
  | zero => simp [slabEdge]
  | succ n ih =>
    obtain ⟨ha,hb,_⟩ := slabEdge_range hd hdb hbe n
    rw [Finset.sum_range_succ,ih,chargePieces,X.highCharge_apply i j hd ha hb hr,
      JointSpectrum.slab,ContinuousLinearMap.sub_apply,slabEdge_succ]
    abel

theorem ContinuumSector.tail_limit (hd : 0 ≤ d) (hdb : d < b) (hbe : b ≤ e)
    (hr : 0 < r) (v : H) :
    Tendsto (fun n => ∑ k ∈ Finset.range n, X.chargePieces i j e b d r k v)
      atTop (𝓝 ((X.fields.localCharge i j r ((S.input d).includeBand v) : H) -
        X.boundedCharge i j b d r v)) := by
  have he := (hd.trans_lt hdb).trans_le hbe
  simp_rw [X.pieces_sum i j hd hdb hbe hr v,X.boundedCharge_apply i j hd hdb.le hr]
  exact (S.strong_cuts (slabEdge_tendsto he b) _).sub_const _

theorem ContinuumSector.tail_size
    (w : DyadicGrowth (fun p => originOp (X.fields.form (i p))) K m)
    (hd : 0 ≤ d) (hdb : d < b) (hbe : b ≤ e) (he : e ≤ 1) (hr : 1 ≤ r) (v : H) :
    ‖(X.fields.localCharge i j r ((S.input d).includeBand v) : H) -
        X.boundedCharge i j b d r v‖ ≤
      2 * (chargeCost j (m+5) * (K*e^5) / (b-d)^(m+5) / r) * ‖v‖ := by
  have he' := (hd.trans_lt hdb).trans_le hbe
  have hr' := zero_lt_one.trans_le hr
  have hk := w.1
  let T := chargeCost j (m+5) * (K*e^5) / (b-d)^(m+5) / r
  have hsum := (half_sum T).mul_right ‖v‖
  exact le_of_tendsto_of_tendsto (X.tail_limit i j hd hdb hbe hr' v).norm
    hsum.tendsto_sum_nat (Eventually.of_forall fun n =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ =>
        ((X.chargePieces i j e b d r k).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right (fixed_block k
            (X.piece_bound i j w hd hdb hbe he r k) hr (sub_pos.mpr hdb)
            (by positivity) (chargeCost_nonneg j _)) (norm_nonneg _))))

set_option maxRecDepth 4096 in
theorem ContinuumSector.charge_dies (hd : 0 < d) (hdb : d < b) (hb : b ≤ 1)
    (hz : ∀ p, originOp (X.fields.form (i p)) b = 0) :
    ChargeDies S (X.fields.tensors i) d := by
  have hsmall (p : TripleIndex) : ∃ b₀ C : ℝ, 0 < b₀ ∧ ∀ e, 0 < e → e ≤ b₀ →
      ‖originOp (X.fields.form (i p)) e‖ ≤ C * e^5 := by
    refine ⟨b,0,hd.trans hdb,?_⟩
    intro e _ heb
    rw [originOp,← physicalPoint_nested _ heb,← originOp,hz,mul_zero,zero_mul,norm_zero,
      zero_mul]
  obtain ⟨K,m,hg⟩ := sector_growth (fun p => X.fields.form (i p)) hsmall
  intro v hv
  have hv' : (S.input d).includeBand v = v := Subtype.ext hv
  let T := chargeCost 0 (m+5) * (K*b^5) / (b-d)^(m+5)
  have ht : Tendsto (fun r : ℝ => 2*(T/r)*‖(v : H)‖) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using
      (((tendsto_const_nhds (x := T)).div_atTop tendsto_id).const_mul 2).mul_const ‖(v : H)‖
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ ht
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  have h0 : X.boundedCharge i 0 b d r = 0 := by
    apply norm_le_zero_iff.mp
    simpa using X.boundedCharge_bound i 0 b d r (M := 0) (fun p => by rw [hz,norm_zero])
  have h := X.tail_size i 0 hg hd.le hdb le_rfl hb hr v
  rw [hv',h0,ContinuousLinearMap.zero_apply,sub_zero] at h
  unfold ContinuumFields.localCharge at h
  unfold T
  exact h

#print axioms XuGap.ContinuumSector.piece_bound
#print axioms XuGap.ContinuumSector.pieces_sum
#print axioms XuGap.ContinuumSector.tail_limit
#print axioms XuGap.ContinuumSector.tail_size
#print axioms XuGap.ContinuumSector.charge_dies

end XuGap
