import SectorGap.ChargeDomain
import SectorGap.E4
import WardProof.SectorModel
import GoT.Lib.Energy

/-!
# The real charges, physical translations and the closed gap

Match all four translation generators on the common core, by applying
the actual joint energy projections and then taking their strong limit.
The time component gives the same Hamiltonian form. The lower bound for
the real squares holds even off the smooth space, on the intersection
of the four maximal domains.
-/

noncomputable section
open Filter GoT GoT.Ward XuGap
open scoped InnerProductSpace LinearPMap ComplexConjugate Topology

namespace SectorGap.Charges

variable {T : Theory} {e : ℝ} (A : Continuum T)

theorem momentum (j : Fin 4) (v : A.M.J.resolution.smooth) :
    (A.M.Z.fields.susy.P j v : T.H) =
    (if j = 0 then 1 else -1 : ℂ) • (T.U.P j (WardProof.SectorModel.low A.M.toBase v) : T.H) := by
  apply tendsto_nhds_unique (A.M.J.cut_tendsto _)
  refine (A.M.J.cut_tendsto _).congr (fun n => ?_)
  exact (WardProof.SectorModel.cut_P A.M.toBase n j
    (WardProof.SectorModel.low A.M.toBase v)).trans
      (A.M.Z.generators j n (Nat.cast_nonneg _) v).symm

theorem form (h : SYM T) (g : PhysicalGap T e) (u : T.U.smooth) :
    e * ‖(u : T.H) - ⟪(T.Ω : T.H),(u : T.H)⟫_ℂ • (T.Ω : T.H)‖^2 ≤
      (⟪(u : T.H),(T.U.P 0 u : T.H)⟫_ℂ).re := by
  let c := ⟪(T.Ω : T.H),(u : T.H)⟫_ℂ
  let v := u - c • T.Ω
  have orth : ⟪(T.Ω : T.H),(v : T.H)⟫_ℂ = 0 := by
    simp [v,c,inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,h.vacuum_norm]
  have zero : ⟪(T.Ω : T.H),(T.U.P 0 u : T.H)⟫_ℂ = 0 := by
    rw [GoT.Energy.P_symm,g.ground,Submodule.coe_zero,inner_zero_left]
  have k : T.U.P 0 v = T.U.P 0 u := by
    simp [v,g.ground]
  have a := g.form v orth
  rw [k,show (v : T.H) = (u : T.H) - c • (T.Ω : T.H) from rfl,
    inner_sub_left,inner_smul_left,zero,mul_zero,sub_zero] at a
  exact a

theorem smooth (h : SYM T) (g : PhysicalGap T e) (v : A.M.J.resolution.smooth) :
    e * ‖(v : T.H) - ⟪(T.Ω : T.H),(v : T.H)⟫_ℂ • (T.Ω : T.H)‖^2 ≤
      (⟪v,A.M.Z.fields.susy.P 0 v⟫_ℂ).re := by
  change _ ≤ (⟪(v : T.H),(A.M.Z.fields.susy.P 0 v : T.H)⟫_ℂ).re
  rw [momentum,if_pos rfl,one_smul]
  exact form h g (WardProof.SectorModel.low A.M.toBase v)

theorem coercive (h : SYM T) (g : PhysicalGap T e)
    {x : T.H} {y : Fin 2 → Bool → T.H} (a : Graph A.M.Z x y) :
    8 * (e * ‖x - ⟪(T.Ω : T.H),x⟫_ℂ • (T.Ω : T.H)‖^2) ≤ normSum y := by
  obtain ⟨hx,_,hy⟩ := limit A.M.Z a
  have c := (tendsto_const_nhds (x := (T.Ω : T.H))).inner (𝕜 := ℂ) hx
  have d := hx.sub (c.smul (tendsto_const_nhds (x := (T.Ω : T.H))))
  refine le_of_tendsto_of_tendsto' (((d.norm.pow 2).const_mul e).const_mul (8 : ℝ))
    hy (fun n => ?_)
  exact mul_le_mul_of_nonneg_left (smooth A h g (cutVector A.M.Z n x)) (by norm_num)

theorem kernel (h : SYM T) (g : PhysicalGap T e) (x : T.H) :
    Graph A.M.Z x 0 ↔ x = ⟪(T.Ω : T.H),x⟫_ℂ • (T.Ω : T.H) := by
  constructor
  · intro a
    have k := coercive A h g a
    rw [show normSum (0 : Fin 2 → Bool → T.H) = 0 by simp [normSum]] at k
    by_contra ne
    exact (not_lt.mpr k) (mul_pos (by norm_num)
      (mul_pos g.positive (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ne)) _)))
  intro eq
  let u := ⟪(T.Ω : T.H),x⟫_ℂ • A.M.Z.fields.vacuum
  have ux : (u : T.H) = x := by
    dsimp only [u]
    rw [Submodule.coe_smul,A.M.vacuum,← eq]
  have v : (fun i b => (axis A.M.Z.fields.susy i (phase b) u : T.H)) = 0 := by
    funext i b
    change (axis A.M.Z.fields.susy i (phase b) u : T.H) = 0
    dsimp only [u]
    rw [map_smul,vacuum,smul_zero,Submodule.coe_zero]
  have q := core A.M.Z u
  rw [ux,v] at q
  exact q

/-- One and the same H1 continuum model, with products interpreted on
its smooth space and closed evaluations interpreted by Graph. -/
structure Four (A : Continuum T) (e : ℝ) : Prop where
  translations : ∀ j (v : A.M.J.resolution.smooth),
    (A.M.Z.fields.susy.P j v : T.H) =
    (if j = 0 then 1 else -1 : ℂ) • (T.U.P j (WardProof.SectorModel.low A.M.toBase v) : T.H)
  anticommutator : ∀ i j z w,
    anti (axis A.M.Z.fields.susy i z) (axis A.M.Z.fields.susy j w) =
      (z * conj w * 2) • bispinor A.M.Z.fields.susy.P i j +
      (w * conj z * 2) • bispinor A.M.Z.fields.susy.P j i
  self : ∀ i z, Essential (op A.M.Z.fields.susy i z)
  all : ∀ z, Essential (blend A.M.Z.fields.susy z)
  unique : ∀ (z : Fin 2 → ℂ) (R : T.H →ₗ.[ℂ] T.H),
    blend A.M.Z.fields.susy z ≤ R → IsSelfAdjoint R → R = (blend A.M.Z.fields.susy z)†
  odd : ∀ i z, axis A.M.Z.fields.susy i z * A.M.Z.fields.grade.core =
    -(A.M.Z.fields.grade.core * axis A.M.Z.fields.susy i z)
  annihilate : ∀ i z, axis A.M.Z.fields.susy i z A.M.Z.fields.vacuum = 0
  common : ∀ x, (∃ y, Graph A.M.Z x y) ↔ ∃ B : ℝ, ∀ n, cutEnergy A.M.Z n x ≤ B
  energy : ∀ x y, Graph A.M.Z x y →
    Tendsto (fun n => 8 * cutEnergy A.M.Z n x) atTop (𝓝 (normSum y))
  estimate : ∀ x y, Graph A.M.Z x y →
    8 * (e * ‖x - ⟪(T.Ω : T.H),x⟫_ℂ • (T.Ω : T.H)‖^2) ≤ normSum y
  kernel : ∀ x, Graph A.M.Z x 0 ↔ x = ⟪(T.Ω : T.H),x⟫_ℂ • (T.Ω : T.H)

theorem four (h : SYM T) (g : PhysicalGap T e) : Four A e :=
  ⟨momentum A,algebra A.M.Z.fields.susy,essential A.M.Z,all_directions A.M.Z,
    fun z _ => (all_directions A.M.Z z).unique,odd A.M.Z,vacuum A.M.Z,
    domain A.M.Z,fun _ _ a => (limit A.M.Z a).2.2,
    fun _ _ a => coercive A h g a,kernel A h g⟩

end SectorGap.Charges

#print axioms SectorGap.Charges.momentum
#print axioms SectorGap.Charges.coercive
#print axioms SectorGap.Charges.kernel
#print axioms SectorGap.Charges.four
