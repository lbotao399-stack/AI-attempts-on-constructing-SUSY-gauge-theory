import AxialCurrent.Mixed
import TraceSpin.Vacuum
import TraceSpin.Separation

/-! On the vacuum orbit the mixed kernel is killed by both charges. The norm calculation follows the one for variations_zero in LatticeDag.Split.Charges.Scale. -/

noncomputable section

open Filter Topology Set Function
open Complex Matrix GoT GoT.Theory GoT.WardLib LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.FieldNodes LatticeDag.Symmetry LatticeDag.Split
open LatticeDag.NameList LatticeDag.RingSplit Recon.Quarter
open LatticeDag.RingSplit.FreeModel (freeM)
open scoped SchwartzMap ComplexConjugate InnerProductSpace
open MeasureTheory LatticeDag.Action LatticeDag.Charges LatticeDag.WardLabels
open LatticeDag.Flow
open LatticeDag.Xi LatticeDag.Decay
open TraceSpin
namespace AxialCurrent

def Separates (T : Theory) : Prop :=
  ∀ V, (∀ g f, T.field (T.rot g V) f T.Ω = 0) → V = 0

variable {T : Theory}

theorem square_zero (ca : ChargeActionT T) (i : Fin 2) (v : T.U.smooth)
    (z : (T.Q i * T.Qb i + T.Qb i * T.Q i) v = 0) : T.Q i v = 0 := by
  have sq (α : Fin 2) (v : T.U.smooth) : (⟪(v : T.H), ((T.Q α * T.Qb α + T.Qb α * T.Q α) v : T.H)⟫_ℂ).re =
      -(‖(T.Q α v : T.H)‖ ^ 2 + ‖(T.Qb α v : T.H)‖ ^ 2) := by
    have s' : ∀ v w : T.U.smooth, ⟪(w : T.H), (T.Q α v : T.H)⟫_ℂ = -⟪(T.Qb α w : T.H), (v : T.H)⟫_ℂ := fun v w => by
      have := congrArg conj (ca.star α w v)
      rw [inner_conj_symm, map_neg, inner_conj_symm] at this
      rw [this, neg_neg]
    rw [LinearMap.add_apply, Submodule.coe_add, inner_add_right, Module.End.mul_apply, Module.End.mul_apply, s' (T.Qb α v) v,
      ca.star α (T.Q α v) v, ← inner_self_eq_norm_sq (𝕜 := ℂ),
      ← inner_self_eq_norm_sq (𝕜 := ℂ)]
    simp only [Complex.add_re, Complex.neg_re, RCLike.re_eq_complex_re]; ring
  have p := sq i v
  rw [z,Submodule.coe_zero,inner_zero_right,Complex.zero_re] at p
  refine Subtype.ext (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_))
  nlinarith [sq_nonneg ‖(T.Q i v : T.H)‖, sq_nonneg ‖(T.Qb i v : T.H)‖]

theorem kill_rot (sp : ChargeSpinT T) {V : T.L} (z : ∀ i l, mixedQ T i l V = 0)
    (A B : SL2) (u v : Fin 2) : mixedQ T u v (T.rot (A,B) V) = 0 := by
  apply cancel_pair (T := T) A B (fun i l => mixedQ T i l (T.rot (A,B) V)) _ u v
  intro i l
  rw [← mix_rot sp,z,map_zero]

theorem killed (sep : Separates T) (ca : ChargeActionT T) (sp : ChargeSpinT T)
    {V : T.L} (z : ∀ i l, mixedQ T i l V = 0) (i : Fin 2) : T.δ i V = 0 := by
  apply sep
  rintro ⟨A,B⟩ g
  have kill (u) : state T g (T.δ u (T.rot (A,B) V)) = 0 := by
    rw [(transfer ca g _ _).1]
    apply square_zero ca
    have t := congrArg (state T g) (kill_rot sp z A B u u)
    rw [mixedQ,LinearMap.add_apply,Module.End.mul_apply,Module.End.mul_apply,
      show ∀ X Y : T.L, state T g (X+Y) = state T g X + state T g Y from
        fun X Y => by simp [state],
      (transfer ca g _ _).1,(transfer ca g _ _).2,(transfer ca g _ _).2,
      (transfer ca g _ _).1] at t
    exact t.trans (by simp [state])
  unfold state at kill
  simp only [sp.spin,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,kill,
    smul_zero,Finset.sum_const_zero]

end AxialCurrent

#print axioms AxialCurrent.square_zero
#print axioms AxialCurrent.kill_rot
#print axioms AxialCurrent.killed
