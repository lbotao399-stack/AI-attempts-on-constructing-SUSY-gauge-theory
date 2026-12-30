import SectorGap.TwoFilters
import SectorGap.Projection
import GoT.Proof.EnergyDense

/-!
# A normal lowering operator vanishes

Allow four different linear functionals on momentum space. A
strict decrease of any one suffices. Only symmetry on the common
smooth domain is used. No affiliated closures or strong commutation.
-/

noncomputable section

open scoped InnerProductSpace ComplexConjugate Topology Pointwise
open GoT GoT.PoincareRep GoT.Band GoT.TransferSupport Filter MeasureTheory Set

namespace SectorGap.Frequency

variable {T : Theory} (h : SYM T)

/-- A compact spectral cutoff, including its transition region. -/
theorem cutoff {K W : Set E4} (k : IsCompact K) (o : IsOpen W) (s : K ⊆ W) :
    ∃ b : Test, HasCompactSupport (symbol b) ∧ tsupport (symbol b) ⊆ W ∧
      ∀ p ∈ K, symbol b p = 1 := by
  obtain ⟨a,ha,su,e,_⟩ := exists_cutoff k o s
  refine ⟨ofSym a,by rwa [symbol_ofSym],by rwa [symbol_ofSym],?_⟩
  rw [symbol_ofSym]
  exact fun p hp => (e.filter_mono (nhds_le_nhdsSet hp)).self_of_nhds

include h in
/-- A spectral hole for the vacuum vector. -/
theorem vacuum_hole {S : Set E4} (sp : T.U.SpectrumIn S) (V : T.L) {f : Test}
    (k : HasCompactSupport (symbol f)) (miss : Disjoint (tsupport (symbol f)) S) :
    T.field V f T.Ω = 0 := by
  obtain ⟨b,_,_,one⟩ := cutoff (K := tsupport (symbol f)) k isOpen_univ (subset_univ _)
  have eq : conv f b = f := by
    refine symbol_inj (funext fun p => ?_)
    rw [symbol_conv]
    by_cases hp : symbol f p = 0
    · rw [hp,zero_mul]
    rw [one p (subset_tsupport _ hp),mul_one]
  apply Move.ext_weak T.U
  intro w
  have z := elt_conv h V w T.Ω f b
  rw [eq] at z
  have a (x : E4) : T.U.trans x (T.field V b T.Ω) =
      (T.field V (tr x b) T.Ω : T.H) := by
    have m := Move.move_field h V b x T.Ω
    rw [show T.U.move x T.Ω = T.Ω from Subtype.ext (h.vacuum_trans x)] at m
    exact congrArg Subtype.val m
  change elt V w T.Ω f = ⟪(w : T.H),(0 : T.U.smooth).val⟫_ℂ
  rw [← z]
  have t := congrArg (fun v : T.H => ⟪(w : T.H),v⟫_ℂ) (sp f miss (T.field V b T.Ω))
  dsimp only at t
  rw [← integral_inner (T.U.smear_integrable f (T.field V b T.Ω))] at t
  simp only [inner_smul_right,a] at t
  exact t

include h in
/-- Low bands separate all smooth vectors. -/
theorem test_low {w : T.U.smooth}
    (z : ∀ E : ℝ, 0 ≤ E → ∀ v ∈ T.U.low E, ⟪v,(w : T.H)⟫_ℂ = 0) : w = 0 := by
  by_contra n
  have b : 0 < ‖(w : T.H)‖^2 := pow_pos (norm_pos_iff.mpr fun k => n (Subtype.ext k)) 2
  let c := (⟪(w : T.H),(T.U.P 0 w : T.H)⟫_ℂ).re
  let E := max 0 (c / ‖(w : T.H)‖^2 + 1)
  have pe : 0 ≤ E := le_max_left _ _
  have t := (Proof.EnergyDense Proof.SymbolBound T.H T.U h.spectrum).2.2.1 E pe w (z E pe)
  have lt : c / ‖(w : T.H)‖^2 < E :=
    (lt_add_one _).trans_le (le_max_right _ _)
  exact (not_lt.mpr t) ((div_lt_iff₀ b).mp lt)

variable (L : E4 →ₗ[ℝ] ℝ)

def Below (v : T.U.smooth) (e : ℝ) : Prop :=
  ∃ b : Test, HasCompactSupport (symbol b) ∧
    (∀ p ∈ tsupport (symbol b), L p < e) ∧ smear T.U b v = v

theorem below_some (d : ℝ) (hd : 0 < d) (v : T.U.smooth) (b : Test)
    (hb : HasCompactSupport (symbol b)) (e : smear T.U b v = v) :
    ∃ n : ℕ, Below L v (n*d) := by
  obtain ⟨a,ha⟩ := (show IsCompact (tsupport (symbol b)) from hb).bddAbove_image
    L.continuous_of_finiteDimensional.continuousOn
  obtain ⟨n,hn⟩ := exists_nat_gt (a / d)
  exact ⟨n,b,hb,fun p hp => (ha ⟨p,hp,rfl⟩).trans_lt ((div_lt_iff₀ hd).mp hn),e⟩

include h in
theorem lower {d : ℝ} (V : T.L) {f : Test} (k : HasCompactSupport (symbol f))
    (drop : ∀ p ∈ tsupport (symbol f), L p ≤ -d)
    {v : T.U.smooth} {e : ℝ} (hv : Below L v e) : Below L (T.field V f v) (e-d) := by
  obtain ⟨b,hb,s,hv⟩ := hv
  have K : IsCompact (tsupport (symbol f) + tsupport (symbol b)) :=
    (show IsCompact (tsupport (symbol f)) from k).add hb
  obtain ⟨c,hc,sc,one⟩ := cutoff K
    (isOpen_lt L.continuous_of_finiteDimensional (continuous_const (y := e-d))) (by
      rintro _ ⟨p,hp,q,hq,rfl⟩
      change L (p+q) < e-d
      rw [map_add]
      linarith [drop p hp,s q hq])
  exact ⟨c,hc,fun _ hq => sc hq,filter_keep h V v b f c hv
    fun p q hp hq => one _ ⟨p,subset_tsupport _ hp,q,subset_tsupport _ hq,rfl⟩⟩

/-- A field commuting with its formal adjoint, with the vacuum
commutator already shown to vanish. -/
def Normal (T : Theory) (V : T.L) (f : Test) : Prop :=
  T.field V f * T.field (T.star V) (TransferSupport.cj f) = T.field (T.star V) (TransferSupport.cj f) * T.field V f

include h in
theorem descend {V : T.L} {f : Test} (norm : Normal T V f) (v : T.U.smooth)
    (twice : T.field V f (T.field V f v) = 0) : T.field V f v = 0 := by
  let X := T.field V f
  let Y := T.field (T.star V) (TransferSupport.cj f)
  have t (u w : T.U.smooth) : ⟪(w : T.H),(X u : T.H)⟫_ℂ =
      ⟪(Y w : T.H),(u : T.H)⟫_ℂ := h.field_star V f (TransferSupport.cj f) (TransferSupport.cj_apply f) u w
  have eq : X (Y (X v)) = 0 := by
    change (X * Y) (X v) = 0
    rw [show X * Y = Y * X from norm]
    change Y (X (X v)) = 0
    exact (congrArg Y twice).trans (map_zero Y)
  have z : Y (X v) = 0 := by
    apply Subtype.ext
    change (Y (X v) : T.H) = 0
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [← t,eq,Submodule.coe_zero,inner_zero_right]
  apply Subtype.ext
  change (X v : T.H) = 0
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [t,z,Submodule.coe_zero,inner_zero_left]

include h in
theorem normal_down (pos : ∀ p ∈ forwardCone, 0 ≤ L p)
    {V : T.L} {f : Test} (k : HasCompactSupport (symbol f))
    {d : ℝ} (hd : 0 < d) (drop : ∀ p ∈ tsupport (symbol f), L p ≤ -d)
    (norm : Normal T V f) : T.field V f = 0 := by
  have small (n : ℕ) (v : T.U.smooth) (hv : Below L v (n*d)) : T.field V f v = 0 := by
    induction n generalizing v with
    | zero =>
      obtain ⟨b,_,s,u⟩ := hv
      have z : v = 0 := by
        apply Subtype.ext
        rw [← u]
        exact h.spectrum b (Set.disjoint_left.mpr fun p hp hc =>
          (not_lt_of_ge (pos p hc)) (by simpa only [Nat.cast_zero,zero_mul] using s p hp)) v
      rw [z,map_zero]
    | succ n ih =>
      apply descend h norm v
      refine ih _ ?_
      have e := lower h L V k drop hv
      rwa [show ((n + 1 : ℕ) : ℝ) * d - d = n*d by push_cast; ring] at e
  have kill (w : T.U.smooth) : T.field (T.star V) (TransferSupport.cj f) w = 0 := by
    refine test_low h (fun E _ v hv => ?_)
    let u : T.U.smooth := ⟨v,low_le_smooth T.U h.spectrum E hv⟩
    obtain ⟨b,hb,_,one,_⟩ := exists_low_cutoff (lt_add_one E)
    obtain ⟨n,below⟩ := below_some L d hd u b hb
      (smear_low_eq_self T.U isClosed_forwardCone subset_rfl h.spectrum hv b one)
    have z := h.field_star V f (TransferSupport.cj f) (TransferSupport.cj_apply f) u w
    rw [small n u below,Submodule.coe_zero,inner_zero_right] at z
    rw [← inner_conj_symm,← show 0 = ⟪(T.field (T.star V) (TransferSupport.cj f) w : T.H),v⟫_ℂ from z,map_zero]
  refine LinearMap.ext fun v => Move.ext_weak T.U fun w => ?_
  rw [h.field_star V f (TransferSupport.cj f) (TransferSupport.cj_apply f),kill]
  simp

end SectorGap.Frequency

#print axioms SectorGap.Frequency.vacuum_hole
#print axioms SectorGap.Frequency.lower
#print axioms SectorGap.Frequency.descend
#print axioms SectorGap.Frequency.normal_down
