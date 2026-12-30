import SectorGap.Shift
import SectorGap.Punctured

/-!
# A bounded form cannot have derivatives of delta at zero transfer

A Fourier plateau may still read a translation-invariant part of
the field. We retain that part until the two-radius comparison.
-/

noncomputable section

open scoped Topology InnerProductSpace
open GoT GoT.Band GoT.PoincareRep GoT.TransferSupport MeasureTheory Set Filter
open SectorGap.Local

namespace SectorGap.Frequency

variable {T : Theory} {V : T.L} {m : ℝ}

structure Plateau (m : ℝ) where
  f : Test
  compact : HasCompactSupport (symbol f)
  support : tsupport (symbol f) ⊆ Metric.ball (0 : E4) (m/2)
  one : ∀ᶠ p in 𝓝 (0 : E4), symbol f p = 1

theorem new_plateau (hm : 0 < m) : Nonempty (Plateau m) := by
  obtain ⟨g,c,s,e,_⟩ := exists_cutoff (isCompact_singleton (x := (0 : E4)))
    Metric.isOpen_ball (singleton_subset_iff.mpr (Metric.mem_ball_self (half_pos hm)))
  exact ⟨⟨ofSym g,by rwa [symbol_ofSym],by rwa [symbol_ofSym],
    by rw [symbol_ofSym]; exact e.filter_mono (nhds_le_nhdsSet (mem_singleton _))⟩⟩

theorem Plateau.integral (P : Plateau m) : ∫ x, P.f x = 1 := by
  simpa [symbol] using P.one.self_of_nhds

def Plateau.broad (P : Plateau m) {r : ℝ} (hr : 0 < r) (sm : r ≤ 1) : Plateau m := by
  let d := Point.scale r hr.ne' P.f
  have c : Continuous fun p : E4 => r • p := by fun_prop
  have k : IsCompact ((fun p : E4 => r • p) '' tsupport (symbol P.f)) := P.compact.isCompact.image c
  have a : tsupport (symbol d) ⊆ (fun p : E4 => r • p) '' tsupport (symbol P.f) := by
    refine closure_minimal (fun p hp => ⟨r⁻¹ • p,subset_tsupport _ ?_,smul_inv_smul₀ hr.ne' p⟩)
      k.isClosed
    intro z
    exact hp ((Point.scale_symbol _ hr _ p).trans z)
  refine ⟨d,k.of_isClosed_subset (isClosed_tsupport _) a,Subset.trans a ?_,?_⟩
  · rintro p ⟨q,hq,rfl⟩
    rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg hr.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) sm).trans_lt
      (by simpa [Metric.mem_ball] using P.support hq)
  have t : Tendsto (fun p : E4 => r⁻¹ • p) (𝓝 0) (𝓝 0) :=
    by simpa using ((show Continuous (fun p : E4 => r⁻¹ • p) by fun_prop).tendsto (0 : E4))
  filter_upwards [t.eventually P.one] with p hp
  exact (Point.scale_symbol _ hr _ p).trans hp

theorem same_plateau (q : Silent (T := T) V (punctured m)) (P Q : Plateau m)
    (y : E4) : T.field V (tr y P.f) = T.field V (tr y Q.f) := by
  let g := tr y (P.f - Q.f)
  have sub : tsupport (symbol g) ⊆ tsupport (symbol P.f) ∪ tsupport (symbol Q.f) := by
    refine closure_minimal (fun p hp => ?_) (isClosed_tsupport _ |>.union (isClosed_tsupport _))
    by_cases s : symbol P.f p = 0
    · right
      refine subset_tsupport _ (fun u => hp (symbol_tr _ _ _ ?_))
      rw [symbol_sub,s,u,sub_self]
    exact Or.inl (subset_tsupport _ s)
  have k := P.compact.isCompact.union Q.compact.isCompact
  have zero : 0 ∉ tsupport (symbol g) := by
    apply not_support
    filter_upwards [P.one,Q.one] with p hp hq
    apply symbol_tr
    rw [symbol_sub,hp,hq,sub_self]
  have z := q g (k.of_isClosed_subset (isClosed_tsupport _) sub)
    (fun p hp => ⟨union_subset P.support Q.support (sub hp),by rintro rfl; exact zero hp⟩)
  rwa [show g = tr y (P.f - Q.f) from rfl,map_sub,map_sub,sub_eq_zero] at z

theorem invariant (h : SYM T) (q : Silent (T := T) V (punctured m)) (P : Plateau m)
    (y : E4) : T.field V (tr y P.f) = T.field V P.f := by
  refine LinearMap.ext fun v => ext_inner_smooth fun w => ?_
  obtain ⟨k,a⟩ := kernel_field h V w v
  obtain ⟨C,_,b⟩ := a.bound
  have lim : Tendsto (fun r : ℝ => C * l1 (tr (r • y) P.f - P.f)) (𝓝[>] 0) (𝓝 0) :=
    by simpa using (delta_small P.f y).const_mul C
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  refine le_of_tendsto_of_tendsto tendsto_const_nhds lim ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ge_mem_nhds zero_lt_one)]
    with r (hr : 0 < r) (sm : r ≤ 1)
  let Q := P.broad hr sm
  have e : T.field V P.f = T.field V Q.f := by
    have e0 (f : Test) : tr 0 f = f := by ext x; simp
    simpa only [e0] using same_plateau q P Q 0
  rw [same_plateau q P Q y,e]
  have est := b (tr y Q.f - Q.f)
  simp only [map_sub,LinearMap.sub_apply,Submodule.coe_sub,inner_sub_right] at est
  exact est.trans_eq (congrArg (C * ·) (l1_delta P.f y hr))

theorem read_plateau (h : SYM T) (q : Silent (T := T) V (punctured m)) (P : Plateau m)
    (f : Test) : T.field V (conv P.f f) = (∫ x, f x) • T.field V P.f := by
  rw [conv_comm]
  refine LinearMap.ext fun v => ext_inner_smooth fun w => ?_
  have e := elt_conv h V w v f P.f
  simp only [elt_apply,invariant h q P,integral_mul_const] at e
  rw [LinearMap.smul_apply,Submodule.coe_smul,inner_smul_right]
  exact e.symm

end SectorGap.Frequency

#print axioms SectorGap.Frequency.read_plateau
