import GapAverage.Port.SectorRoot.Commute
import GapAverage.Port.SectorRoot.Part
import GapAverage.Port.SectorRoot.Root
import GapAverage.Port.SectorRoot.Words

/-! # The leaf `Localization`

SECTORS.md, Lemma 2. The part of the scalar product of words over a set `E` of sectors is a positive form, bounded by the scalar product of the mixture. So it is
an operator `A` (`exists_part`). `A` commutes with the translations and the fields, because both act on words in the same way in all sectors (`part_good`). Its
square root lies in the closed algebra `good`, so it commutes with them too. The spectrum condition is not used. -/

noncomputable section

open scoped ComplexOrder ContDiff ComplexConjugate InnerProductSpace

open MeasureTheory GoT GoT.Theory GoT.PoincareRep LatticeGap LatticeDag.Sectors

open GapAverage.Port

namespace SectorRoot

variable {T : Theory} {D : Decomposition T}

theorem ext_dense {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {S : Set H} (hS : Dense S) {v w : H} (h : ∀ u ∈ S, ⟪u, v⟫_ℂ = ⟪u, w⟫_ℂ) : v = w := by
  refine ext_inner_left ℂ fun u => ?_
  exact hS.induction (P := fun u => ⟪u, v⟫_ℂ = ⟪u, w⟫_ℂ) h (isClosed_eq (by fun_prop) (by fun_prop)) u

section op

variable (hT : Fields T) (hF : ∀ᵐ a ∂D.μ, Fields (D.F a).theory) {E : Set D.Λ} {A : T.H →L[ℂ] T.H}
  (hA : ∀ Y ∈ cpt T, ∀ X ∈ cpt T, ⟪(vec (whole T) Y : T.H), A (vec (whole T) X : T.H)⟫_ℂ = part D E Y X)

include hT hA

theorem part_nonneg : 0 ≤ A := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
  have key (x : T.H) : 0 ≤ ⟪A x, x⟫_ℂ := by
    refine (dense_vec hT).induction (P := fun x => 0 ≤ ⟪A x, x⟫_ℂ) ?_ (isClosed_le continuous_const (by fun_prop)) x
    rintro _ ⟨X, hX, rfl⟩
    rw [← inner_conj_symm, hA X hX X hX, part]
    have e : (fun a => ⟪(vec (D.F a) X : (D.F a).H), (vec (D.F a) X : (D.F a).H)⟫_ℂ) = fun a => ((‖(vec (D.F a) X : (D.F a).H)‖ ^ 2 : ℝ) : ℂ) := by
      funext a; rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [e, integral_complex_ofReal, Complex.conj_ofReal]
    exact_mod_cast integral_nonneg fun a => sq_nonneg _
  intro x
  obtain ⟨a, b⟩ := Complex.nonneg_iff.mp (key x)
  exact ⟨Complex.ext rfl (by simpa using b), a⟩

include hF

theorem part_trans (x : E4) (v : T.H) : A (T.U.trans x v) = T.U.trans x (A v) := by
  refine (dense_vec hT).induction (P := fun v => A (T.U.trans x v) = T.U.trans x (A v)) ?_
    (isClosed_eq (A.continuous.comp (T.U.trans x).continuous) ((T.U.trans x).continuous.comp A.continuous)) v
  rintro _ ⟨X, hX, rfl⟩
  refine ext_dense (dense_vec hT) ?_
  rintro _ ⟨Y, hY, rfl⟩
  have s1 : T.U.trans x (vec (whole T) X : T.H) = (vec (whole T) (shift x X) : T.H) := (vec_shift (whole T) hT x hX).symm
  have s2 : T.U.trans (-x) (vec (whole T) Y : T.H) = (vec (whole T) (shift (-x) Y) : T.H) := (vec_shift (whole T) hT (-x) hY).symm
  rw [Move.inner_trans, s1, s2, hA Y hY _ (shift_mem hX x), hA _ (shift_mem hY (-x)) X hX]
  refine integral_congr_ae (ae_restrict_of_ae (hF.mono fun a ha => ?_))
  beta_reduce
  rw [vec_shift (D.F a) ha x hX, vec_shift (D.F a) ha (-x) hY, Move.inner_trans]

omit hT in
/-- The relation with a field, on words. -/
theorem part_field {V : T.L} {h : Test} (hh : HasCompactSupport h) {X Y : Combo T} (hX : X ∈ cpt T) (hY : Y ∈ cpt T) :
    ⟪(vec (whole T) Y : T.H), A (T.field V h (vec (whole T) X) : T.H)⟫_ℂ =
      ⟪(T.field (T.star V) (Deriv.cj h) (vec (whole T) Y) : T.H), A (vec (whole T) X : T.H)⟫_ℂ := by
  have hh' : HasCompactSupport (Deriv.cj h) := hh.comp_left (g := conj) (map_zero _)
  have e1 : T.field V h (vec (whole T) X) = vec (whole T) (op V h X) := (vec_op (whole T) V h X).symm
  have e2 : T.field (T.star V) (Deriv.cj h) (vec (whole T) Y) = vec (whole T) (op (T.star V) (Deriv.cj h) Y) := (vec_op (whole T) _ _ Y).symm
  rw [e1, e2, hA Y hY _ (op_mem hh hX), hA _ (op_mem hh' hY) X hX]
  refine integral_congr_ae (ae_restrict_of_ae (hF.mono fun a ha => ?_))
  beta_reduce
  rw [vec_op, vec_op]
  exact ha.field_star V h (Deriv.cj h) (fun _ => rfl) _ _

theorem part_good : A ∈ good hT := by
  have c := part_trans hT hF hA
  have sa := (ContinuousLinearMap.nonneg_iff_isPositive A).mp (part_nonneg hT hA)
  have sym (v w : T.H) : ⟪A v, w⟫_ℂ = ⟪v, A w⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, sa.isSelfAdjoint.adjoint_eq]
  -- on the vectors of words
  have s1 {V : T.L} {h : Test} (hh : HasCompactSupport h) {Y : Combo T} (hY : Y ∈ cpt T) :
      A (T.field V h (vec (whole T) Y) : T.H) = (T.field V h (restrict A c (vec (whole T) Y)) : T.H) := by
    refine ext_dense (dense_vec hT) ?_
    rintro _ ⟨X, hX, rfl⟩
    rw [part_field hF hA hh hY hX]
    exact (hT.field_star V h (Deriv.cj h) (fun _ => rfl) (restrict A c (vec (whole T) Y)) (vec (whole T) X)).symm
  -- on all smooth vectors
  have s2 {V : T.L} {h : Test} (hh : HasCompactSupport h) (v : T.U.smooth) : A (T.field V h v : T.H) = (T.field V h (restrict A c v) : T.H) := by
    have hh' : HasCompactSupport (Deriv.cj h) := hh.comp_left (g := conj) (map_zero _)
    refine ext_dense (dense_vec hT) ?_
    rintro _ ⟨X, hX, rfl⟩
    calc ⟪(vec (whole T) X : T.H), A (T.field V h v : T.H)⟫_ℂ = ⟪(restrict A c (vec (whole T) X) : T.H), (T.field V h v : T.H)⟫_ℂ := (sym _ _).symm
      _ = ⟪(T.field (T.star V) (Deriv.cj h) (restrict A c (vec (whole T) X)) : T.H), (v : T.H)⟫_ℂ := hT.field_star V h (Deriv.cj h) (fun _ => rfl) _ _
      _ = ⟪A (T.field (T.star V) (Deriv.cj h) (vec (whole T) X) : T.H), (v : T.H)⟫_ℂ := by rw [s1 hh' hX]
      _ = ⟪(T.field (T.star V) (Deriv.cj h) (vec (whole T) X) : T.H), (restrict A c v : T.H)⟫_ℂ := sym _ _
      _ = _ := (hT.field_star V h (Deriv.cj h) (fun _ => rfl) (restrict A c v) (vec (whole T) X)).symm
  refine ⟨c, fun V h hh v w => ?_⟩
  rw [s2 hh]
  exact hT.field_star V h (Deriv.cj h) (fun _ => rfl) (restrict A c v) w

end op

/-- **The leaf.** -/
theorem localization : Localization := fun T hT D hD E _ => by
  have hF := good_fields hD
  obtain ⟨A, hA⟩ := exists_part hT hD.average hF E
  obtain ⟨R, sa, sq, cl⟩ := exists_root (part_nonneg hT hA)
  have mem : R ∈ good hT := (good_closed hT).closure_subset_iff.mpr (Algebra.adjoin_le (Set.singleton_subset_iff.mpr (part_good hT hF hA))) cl
  refine ⟨restrict R mem.1, fun k v => LinearMap.congr_fun (energy_comm R mem.1 k) v, fun V h hh v => field_comm hT mem.1 mem.2 hh v, fun X hX Y hY => ?_⟩
  change ⟪R (vec (whole T) Y : T.H), R (vec (whole T) X : T.H)⟫_ℂ = _
  rw [← ContinuousLinearMap.adjoint_inner_right, sa.adjoint_eq, ← ContinuousLinearMap.mul_apply, sq]
  exact hA Y hY X hX

end SectorRoot
