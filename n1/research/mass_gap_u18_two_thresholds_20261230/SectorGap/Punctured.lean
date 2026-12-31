import SectorGap.Lowering
import GoT.Proof.AdjointAlgebra
import GoT.Proof.RealFormDense

/-!
# From normality and a vacuum gap to a punctured ball of zero field transfers

A time interval alone would leave the entire zero-frequency hyperplane.
Use four positive linear forms and split the Fourier test.
-/

noncomputable section

open scoped Topology InnerProductSpace ComplexConjugate
open GoT GoT.Band GoT.PoincareRep GoT.TransferSupport Filter Set

namespace SectorGap.Frequency

variable {T : Theory} {V : T.L} {m : ℝ}

def CCR (T : Theory) (V : T.L) : Prop :=
  ∀ f : Test, ∃ c : ℂ,
    T.field V f * T.field (T.star V) (TransferSupport.cj f) - T.field (T.star V) (TransferSupport.cj f) * T.field V f =
      c • (1 : Module.End ℂ T.U.smooth)

def Silent (V : T.L) (O : Set E4) : Prop :=
  ∀ f : Test, HasCompactSupport (symbol f) → tsupport (symbol f) ⊆ O → T.field V f = 0

def punctured (m : ℝ) : Set E4 := Metric.ball (0 : E4) (m/2) \ {0}

theorem mirror {f : Test} (k : HasCompactSupport (symbol f)) :
    HasCompactSupport (symbol (TransferSupport.cj f)) ∧
    ∀ p ∈ tsupport (symbol (TransferSupport.cj f)), -p ∈ tsupport (symbol f) := by
  have comp := (show IsCompact (tsupport (symbol f)) from k).image
    (continuous_neg : Continuous (fun p : E4 => -p))
  have sub : tsupport (symbol (TransferSupport.cj f)) ⊆ (fun p : E4 => -p) '' tsupport (symbol f) := by
    refine closure_minimal (fun p hp => ?_) comp.isClosed
    change symbol (TransferSupport.cj f) p ≠ 0 at hp
    rw [symbol_cj] at hp
    exact ⟨-p,subset_tsupport _ (fun e => hp (by rw [e,map_zero])),neg_neg p⟩
  refine ⟨comp.of_isClosed_subset (isClosed_tsupport _) sub,?_⟩
  intro p hp
  obtain ⟨q,hq,rfl⟩ := sub hp
  simpa

theorem punctured_neg (m : ℝ) {p : E4} (k : p ∈ punctured m) : -p ∈ punctured m := by
  simpa [punctured,Metric.mem_ball] using k

theorem misses (m : ℝ) : Disjoint (punctured m) (gapped m) := by
  refine Set.disjoint_left.mpr fun p hp h => ?_
  rcases h with e | ⟨a,b⟩
  · exact hp.2 (mem_singleton_iff.mpr e)
  have q : ‖p‖ < m/2 := by simpa [Metric.mem_ball] using hp.1
  have x : |p 0| ≤ ‖p‖ := by simpa using (PiLp.norm_apply_le p 0)
  have s : 0 ≤ spaceSq p := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  nlinarith [le_abs_self (p 0),norm_nonneg p]

theorem normal_hole (h : SYM T) (gap : T.U.SpectrumIn (gapped m)) (c : CCR T V)
    {f : Test} (k : HasCompactSupport (symbol f)) (u : tsupport (symbol f) ⊆ punctured m) :
    Normal T V f := by
  obtain ⟨a,e⟩ := c f
  have z := vacuum_hole h gap V k ((misses m).mono_left u)
  have m' := mirror k
  have w := vacuum_hole h gap (T.star V) m'.1 ((misses m).mono_left
    (fun p hp => by simpa using punctured_neg m (u (m'.2 p hp))))
  have t := LinearMap.congr_fun e T.Ω
  simp only [LinearMap.sub_apply,Module.End.mul_apply,z,w,map_zero,sub_zero,
    LinearMap.smul_apply,Module.End.one_apply] at t
  have vo : T.Ω ≠ 0 := by
    intro eo
    have n := h.vacuum_norm
    rw [eo,Submodule.coe_zero,norm_zero] at n
    exact zero_ne_one n
  have ha : a = 0 := (smul_eq_zero.mp t.symm).resolve_right vo
  exact sub_eq_zero.mp (by rwa [ha,zero_smul] at e)

theorem downward (h : SYM T) (L : E4 →ₗ[ℝ] ℝ) (pos : ∀ p ∈ forwardCone, 0 ≤ L p)
    {f : Test} (k : HasCompactSupport (symbol f)) (normal : Normal T V f)
    (neg : ∀ p ∈ tsupport (symbol f), L p < 0) : T.field V f = 0 := by
  have b : ∃ d : ℝ, 0 < d ∧ ∀ p ∈ tsupport (symbol f), L p ≤ -d := by
    by_cases ne : (tsupport (symbol f)).Nonempty
    · obtain ⟨a,ha,mx⟩ := (show IsCompact (tsupport (symbol f)) from k).exists_isMaxOn
        ne L.continuous_of_finiteDimensional.continuousOn
      exact ⟨-L a,neg_pos.mpr (neg a ha),fun p hp => by rw [neg_neg]; exact mx hp⟩
    exact ⟨1,one_pos,fun p hp => (ne ⟨p,hp⟩).elim⟩
  obtain ⟨d,hd,drop⟩ := b
  exact normal_down h L pos k hd drop normal

theorem upward (h : SYM T) (L : E4 →ₗ[ℝ] ℝ) (pos : ∀ p ∈ forwardCone, 0 ≤ L p)
    {f : Test} (k : HasCompactSupport (symbol f)) (normal : Normal T V f)
    (up : ∀ p ∈ tsupport (symbol f), 0 < L p) : T.field V f = 0 := by
  obtain ⟨kc,sc⟩ := mirror k
  have a : Normal T (T.star V) (TransferSupport.cj f) := by
    unfold Normal
    rw [(Proof.AdjointAlgebra Proof.RealFormDense T h).1 V,
      show TransferSupport.cj (TransferSupport.cj f) = f from by ext x; simp [TransferSupport.cj_apply]]
    exact Eq.symm normal
  have z := downward h L pos kc a (fun p hp => by simpa using up _ (sc p hp))
  refine LinearMap.ext fun v => Move.ext_weak T.U fun w => ?_
  rw [h.field_star V f (TransferSupport.cj f) (TransferSupport.cj_apply f),z]
  simp

theorem ts_mono {f g : Test} (z : ∀ p, symbol g p = 0 → symbol f p = 0) :
    tsupport (symbol f) ⊆ tsupport (symbol g) :=
  closure_mono fun p hp e => hp (z p e)

theorem not_support {f : Test} {p : E4} (z : ∀ᶠ q in 𝓝 p, symbol f q = 0) :
    p ∉ tsupport (symbol f) := by
  intro hp
  obtain ⟨q,e,s⟩ := mem_closure_iff_nhds.mp hp _ z
  exact s e

/-- A split of a single compact Fourier symbol into two compact symbols. -/
theorem Silent.union {A B : Set E4} (a : Silent (T := T) V A) (b : Silent (T := T) V B)
    (oa : IsOpen A) (ob : IsOpen B) : Silent (T := T) V (A ∪ B) := by
  intro f k sub
  have cf : IsCompact (tsupport (symbol f)) := k
  obtain ⟨χ,_,s,e,_⟩ := exists_cutoff (K := tsupport (symbol f) ∩ Bᶜ)
    (cf.inter_right ob.isClosed_compl) oa (fun p hp => (sub hp.1).resolve_right hp.2)
  let g := conv f (ofSym χ)
  have value (p : E4) : symbol g p = symbol f p * χ p := by
    rw [show g = conv f (ofSym χ) from rfl,symbol_conv,symbol_ofSym]
  have l : tsupport (symbol g) ⊆ tsupport (symbol f) :=
    ts_mono fun p h => by rw [value,h,zero_mul]
  have r : tsupport (symbol (f-g)) ⊆ tsupport (symbol f) :=
    ts_mono fun p h => by rw [symbol_sub,value,h,zero_mul,sub_self]
  have ga : T.field V g = 0 := a g (cf.of_isClosed_subset (isClosed_tsupport _) l)
    (Subset.trans (closure_mono (s := Function.support (symbol g)) (t := Function.support χ)
      fun p hp eq => hp (by rw [value,eq,mul_zero])) s)
  have gb : T.field V (f-g) = 0 := by
    refine b _ (cf.of_isClosed_subset (isClosed_tsupport _) r) (fun p hp => ?_)
    by_contra hn
    refine not_support ?_ hp
    filter_upwards [e.filter_mono (nhds_le_nhdsSet (show p ∈ tsupport (symbol f) ∩ Bᶜ
      from ⟨r hp,hn⟩))] with q hq
    rw [symbol_sub,value,hq,mul_one,sub_self]
  rwa [map_sub,ga,sub_zero] at gb

def tilt (j : Fin 4) : E4 →ₗ[ℝ] ℝ where
  toFun p := p 0 + p j/2
  map_add' := by intro p q; simp; ring
  map_smul' := by intro r p; simp; ring

theorem tilt_pos (j : Fin 4) (p : E4) (hp : p ∈ forwardCone) : 0 ≤ tilt j p := by
  change 0 ≤ p 0 + p j / 2
  linarith [hp.1, (abs_le.mp (abs_le_of_cone hp j)).1]

theorem tilt_zero {p : E4} (h : ∀ j, tilt j p = 0) : p = 0 := by
  have k (j) : p 0 + p j/2 = 0 := h j
  ext j
  change p j = 0
  linarith [k 0,k j]

def piece (m : ℝ) (j : Fin 4) :=
  {p : E4 | ‖p‖ < m/2 ∧ tilt j p ≠ 0}

theorem piece_open (m : ℝ) (j : Fin 4) : IsOpen (piece m j) :=
  (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_ne_fun (tilt j).continuous_of_finiteDimensional continuous_const)

theorem one_piece (h : SYM T) (gap : T.U.SpectrumIn (gapped m)) (c : CCR T V) (j : Fin 4) :
    Silent (T := T) V (piece m j) := by
  let B := Metric.ball (0 : E4) (m/2)
  let L := tilt j
  have sub (p) (hp : p ∈ B) (n : L p ≠ 0) : p ∈ punctured m :=
    ⟨hp,fun e => n (by rw [mem_singleton_iff.mp e,map_zero])⟩
  have neg : Silent (T := T) V (B ∩ {p | L p < 0}) := by
    intro f k a
    exact downward h L (tilt_pos j) k
      (normal_hole h gap c k fun p hp => sub p (a hp).1 (a hp).2.ne)
      (fun _ hp => (a hp).2)
  have pos : Silent (T := T) V (B ∩ {p | 0 < L p}) := by
    intro f k a
    exact upward h L (tilt_pos j) k
      (normal_hole h gap c k fun p hp => sub p (a hp).1 (a hp).2.ne')
      (fun _ hp => (a hp).2)
  intro f k a
  apply neg.union pos
    (Metric.isOpen_ball.inter (isOpen_lt L.continuous_of_finiteDimensional continuous_const))
    (Metric.isOpen_ball.inter (isOpen_lt continuous_const L.continuous_of_finiteDimensional)) f k
  intro p hp
  have b : p ∈ B := by simpa [B,Metric.mem_ball] using (a hp).1
  exact (lt_or_gt_of_ne (a hp).2).imp (fun e => ⟨b,e⟩) (fun e => ⟨b,e⟩)

theorem puncture (h : SYM T) (gap : T.U.SpectrumIn (gapped m)) (c : CCR T V) :
    Silent (T := T) V (punctured m) := by
  have a := one_piece h gap c
  have b := (a 0).union (a 1) (piece_open m 0) (piece_open m 1)
  have d := (a 2).union (a 3) (piece_open m 2) (piece_open m 3)
  intro f k s
  apply b.union d ((piece_open m 0).union (piece_open m 1))
    ((piece_open m 2).union (piece_open m 3)) f k
  intro p hp
  obtain ⟨r,n⟩ := s hp
  have e : ∃ j, tilt j p ≠ 0 := by
    by_contra! a
    exact n (mem_singleton_iff.mpr (tilt_zero a))
  obtain ⟨j,a⟩ := e
  have t : p ∈ piece m j := ⟨by simpa [Metric.mem_ball] using r,a⟩
  fin_cases j
  · exact Or.inl (Or.inl t)
  · exact Or.inl (Or.inr t)
  · exact Or.inr (Or.inl t)
  · exact Or.inr (Or.inr t)

end SectorGap.Frequency

#print axioms SectorGap.Frequency.normal_hole
#print axioms SectorGap.Frequency.Silent.union
#print axioms SectorGap.Frequency.puncture
