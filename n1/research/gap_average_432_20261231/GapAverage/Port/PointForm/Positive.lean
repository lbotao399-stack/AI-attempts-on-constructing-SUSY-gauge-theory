import GoT.Defs
import GoT.Lib.Band
import GoT.Lib.Energy
import GoT.Lib.Lorentz
import GoT.Lib.Move
import GoT.Lib.Smear
import GoT.Lib.Terms
import GoT.Proof.EnergyDense
import GoT.Proof.SymbolBound
import GoT.Stmt.EnergyDense
import GoT.Stmt.SymbolBound

/-! # Directions of positive energy

`Up U u` says that the energy in the direction `u` is positive: `-i gen u ≥ 0` on smooth vectors. The spectrum condition gives this for the time direction, and
the Lorentz group for its orbit. The orbit spans all of `E4` (`up_span`). -/

noncomputable section

open scoped ContDiff ComplexConjugate InnerProductSpace

open Complex Matrix GoT GoT.PoincareRep

namespace PointForm

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (U : PoincareRep H)

/-- The energy in the direction `u` is positive. -/
def Up (u : E4) : Prop := ∀ v : U.smooth, 0 ≤ (-I * ⟪(v : H), (U.gen u v : H)⟫_ℂ).re

variable {U}

theorem up_time [CompleteSpace H] (sp : U.SpectrumIn forwardCone) : Up U (EuclideanSpace.single 0 1) := fun v => by
  have := (GoT.Proof.EnergyDense GoT.Proof.SymbolBound H U sp).2.1 v
  have e : U.P 0 = (-I) • U.gen (EuclideanSpace.single 0 1) := rfl
  rw [e, LinearMap.smul_apply, Submodule.coe_smul, inner_smul_right] at this
  exact this

theorem gen_lor (A : SL2) (e : E4) (v : U.smooth) :
    U.lor A (U.gen e v : H) = (U.gen (lorentz A e) ⟨U.lor A v, lor_mem v.2 A⟩ : H) := by
  have d1 := Energy.gen_hasFDerivAt U v
  have d2 := Energy.gen_hasFDerivAt U ⟨U.lor A v, lor_mem v.2 A⟩
  have line (w : E4) : HasDerivAt (fun t : ℝ => t • w) w 0 := by simpa using (hasDerivAt_id (0 : ℝ)).smul_const w
  rw [show (0 : E4) = (0 : ℝ) • e from (zero_smul ℝ e).symm] at d1
  rw [show (0 : E4) = (0 : ℝ) • lorentz A e from (zero_smul ℝ _).symm] at d2
  have c1 := ((U.lor A).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (d1.comp_hasDerivAt (0 : ℝ) (line e))
  have c2 := d2.comp_hasDerivAt (0 : ℝ) (line (lorentz A e))
  have q : (fun t : ℝ => U.lor A (U.trans (t • e) (v : H))) = fun t : ℝ => U.trans (t • lorentz A e) (U.lor A (v : H)) := by
    funext t; rw [U.covariant, map_smul]
  have k := HasDerivAt.unique (f := fun t : ℝ => U.lor A (U.trans (t • e) (v : H))) c1 (by rw [q]; exact c2)
  rw [zero_smul, zero_smul] at k
  exact k

theorem Up.lor {u : E4} (h : Up U u) (A : SL2) : Up U (lorentz A u) := fun v => by
  let w : U.smooth := ⟨U.lor A⁻¹ v, lor_mem v.2 A⁻¹⟩
  have e : (⟨U.lor A w, lor_mem w.2 A⟩ : U.smooth) = v := Subtype.ext (by change U.lor A (U.lor A⁻¹ (v : H)) = v; simp)
  have g := gen_lor A u w
  rw [e] at g
  have := h w
  rw [← (U.lor A).inner_map_map, g] at this
  have e' : U.lor A (w : H) = v := congrArg Subtype.val e
  rwa [e'] at this

/-- Three boosts. -/
def boost : Fin 3 → SL2
  | 0 => ⟨!![5 / 4, 3 / 4; 3 / 4, 5 / 4], by rw [Matrix.det_fin_two_of]; norm_num⟩
  | 1 => ⟨!![5 / 4, -(3 / 4 * I); 3 / 4 * I, 5 / 4], by rw [Matrix.det_fin_two_of]; ring_nf; rw [I_sq]; norm_num⟩
  | 2 => ⟨!![2, 0; 0, 1 / 2], by rw [Matrix.det_fin_two_of]; norm_num⟩

theorem boost_time (i : Fin 3) : lorentz (boost i) (EuclideanSpace.single 0 1) =
    (17 / 8 : ℝ) • EuclideanSpace.single 0 1 + (15 / 8 : ℝ) • EuclideanSpace.single i.succ 1 := by
  refine Lorentz.mink_inj ?_
  rw [mink_lorentz]
  ext a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    simp [boost, mink, pauli, Fin.sum_univ_four, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff, map_ofNat] <;> norm_num

theorem up_span [CompleteSpace H] (sp : U.SpectrumIn forwardCone) : Submodule.span ℝ {u | Up U u} = ⊤ := by
  have m0 : (EuclideanSpace.single 0 1 : E4) ∈ Submodule.span ℝ {u | Up U u} := Submodule.subset_span (up_time sp)
  have mi (i : Fin 3) : (EuclideanSpace.single i.succ 1 : E4) ∈ Submodule.span ℝ {u | Up U u} := by
    have := Submodule.subset_span (R := ℝ) (s := {u | Up U u}) ((up_time sp).lor (boost i))
    rw [boost_time] at this
    have k := Submodule.smul_mem _ (8 / 15 : ℝ) (Submodule.sub_mem _ this (Submodule.smul_mem _ (17 / 8 : ℝ) m0))
    rwa [add_sub_cancel_left, smul_smul, show (8 / 15 : ℝ) * (15 / 8) = 1 by norm_num, one_smul] at k
  refine Submodule.eq_top_iff'.mpr fun x => ?_
  have e : x = ∑ μ, x μ • (EuclideanSpace.single μ 1 : E4) := by
    refine (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr x |>.symm.trans (Finset.sum_congr rfl fun μ _ => ?_)
    simp
  rw [e]
  refine Submodule.sum_mem _ fun μ _ => Submodule.smul_mem _ _ ?_
  refine Fin.cases m0 mi μ

end PointForm
