import LocalBounds.Transport
import LocalBounds.Canonical

/-!
# The four-momentum in the canonical null-cone read

The Pauli inverse, the weak common-domain generators, the complexified
probe directions and the spectral coordinates use the same conventions.
No separate action on the null part is supplied.
-/
noncomputable section
open MeasureTheory Filter Set Topology Classical
open scoped InnerProductSpace
namespace XuGap
open Spectral Compose D12.Canonical
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 160000

variable {H X Z B : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [MeasurableSpace X] {η : Measure X} {S : Model H η}
    [MeasurableSpace Z] {μ : Measure Z} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {D : Submodule ℂ H} {A : Superalgebra D} {P : ℝ → D2.Op H} {E : ℝ}

def Compose.nullFreq (p : Four) : D2.V →ₗ[ℝ] ℝ :=
  (Spectral.pair p).comp Spectral.split.toLinearMap

theorem Compose.cart_map {U V : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V]
    [Module ℂ V] (L : U →ₗ[ℂ] V) (f : D1.Vec → U) (i : Fin 4) :
    L (D1.cart f i) = D1.cart (fun u => L (f u)) i := by
  unfold D1.cart
  split_ifs <;> simp only [map_smul,map_add,map_sub]

theorem Compose.cart_momentum (r : EnergyCut (A.P 0) P) (he : 0 ≤ E)
    (i : Fin 4) (x : H) :
    (D1.cart (mom A r E) i) x = (A.P i (r.core he x) : H) := by
  let L : D2.Op H →ₗ[ℂ] H := { toFun := fun T => T x,
                                map_add' := fun _ _ => rfl,
                                map_smul' := fun _ _ => rfl }
  let V : Module.End ℂ D →ₗ[ℂ] H := { toFun := fun T => (T (r.core he x):H),
                                       map_add' := fun _ _ => rfl,
                                       map_smul' := fun _ _ => rfl }
  change L (D1.cart (mom A r E) i) = V (A.P i)
  have h (a : D1.Vec) : L (mom A r E a) = V (D1.spin A.P a) :=
    physical_momentum A r he a x
  rw [cart_map]
  simp_rw [h]
  rw [← cart_map,D1.cart_spin]

theorem Compose.assemble (W : H →L[ℂ] Lp B 2 μ) (F : D1.Vec → D2.Op H)
    (x : H) {f : Z → Fin 4 → B} (read : ∀ i, ∀ᵐ z ∂μ, W (D1.cart F i x) z = f z i)
    (u : D2.Dir) :
    ∀ᵐ z ∂μ, W (applyDir F u x) z =
      ∑ i, ((u.1 i:ℂ) + Complex.I * u.2 i) • f z i := by
  let c (i : Fin 4) := (u.1 i:ℂ) + Complex.I * u.2 i
  let Y (i : Fin 4) := c i • D1.cart F i x
  have h (i : Fin 4) : ∀ᵐ z ∂μ, W (Y i) z = c i • f z i := by
    unfold Y
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul (c i) (W (D1.cart F i x)),read i] with z a b
    rw [a,Pi.smul_apply,b]
  simp only [applyDir,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply]
  filter_upwards [lp_sum W Y Finset.univ,ae_all_iff.mpr h] with z hz w
  exact hz.trans (Finset.sum_congr rfl fun i _ => w i)

private theorem expansion {U : Type*} [AddCommGroup U] [Module ℝ U] (L : D2.V →ₗ[ℝ] U)
    (x : D2.V) : ∑ i, x i • L (Hook.e i) = L x := by
  have h : x = ∑ i : Fin 4, x i • Hook.e i := by
    ext i
    simp [Hook.e,Finset.sum_apply,Pi.single_apply]
  simpa only [map_sum,map_smul] using (congrArg L h).symm

theorem Compose.sum_amplitude {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    (L : D2.V →L[ℝ] Y) (u : D2.Dir) :
    ∑ i, ((u.1 i:ℂ) + Complex.I * u.2 i) • L (Hook.e i) = D2.amplitude L u := by
  simp only [add_smul,mul_smul,Complex.coe_smul,Finset.sum_add_distrib,← Finset.smul_sum]
  exact congrArg₂ (· + ·) (expansion L.toLinearMap u.1)
    (congrArg (fun z => Complex.I • z) (expansion L.toLinearMap u.2))

theorem Compose.sum_frequency (k : D2.V →ₗ[ℝ] ℝ) (u : D2.Dir) :
    ∑ i, ((u.1 i:ℂ) + Complex.I * u.2 i) * k (Hook.e i) = D2.freq k u := by
  have h (x : D2.V) : ∑ i, (x i:ℂ) * k (Hook.e i) = (k x:ℂ) := by
    simpa only [smul_eq_mul,Complex.ofReal_sum,Complex.ofReal_mul] using
      congrArg Complex.ofReal (expansion k x)
  simp_rw [add_mul,mul_assoc Complex.I]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,h,h]
  rfl

/-- A band-limited momentum in any second representation of the PVM. -/
theorem Compose.momentum_value (r : EnergyCut (A.P 0) P) (he : 0 ≤ E)
    (hp : S.Coordinates A.P) (cut : P E = S.P E)
    {W : H →L[ℂ] Lp B 2 μ} {k : Z → Four} (link : intertwines S W k)
    (u : D2.Dir) (x : H) :
    ∀ᵐ z ∂μ, W (applyDir (mom A r E) u x) z =
      D2.freq (nullFreq (k z)) u • (if (k z).1 ≤ E then W x z else 0) := by
  let y := r.core he x
  have yx : (y:H) = S.P E x := DFunLike.congr_fun cut x
  have low : ∀ᵐ z ∂μ, W y z = if (k z).1 ≤ E then W x z else 0 := by
    rw [yx]
    exact link (Spectral.low E) (measurableSet_le measurable_fst measurable_const) x
  have col (i : Fin 4) : ∀ᵐ z ∂μ, W (D1.cart (mom A r E) i x) z =
      (nullFreq (k z) (Hook.e i):ℂ) • W y z := by
    rw [cart_momentum r he]
    have hm : Measurable (fun p : Four => (Spectral.pair p (basis i):ℂ)) := by
      change Measurable (fun p : Four =>
        ((p.1 * (basis i).1 + ⟪(basis i).2,p.2⟫_ℝ : ℝ):ℂ))
      fun_prop
    exact transport link hm (hp i y)
  filter_upwards [assemble W (mom A r E) x
    (f := fun z i => (nullFreq (k z) (Hook.e i):ℂ) • W y z) col u,low] with z h h₀
  rw [h,← h₀]
  simp_rw [smul_smul]
  rw [← Finset.sum_smul,sum_frequency]

theorem Compose.momentum_origin (r : EnergyCut (A.P 0) P) (he : 0 ≤ E)
    (hp : S.Coordinates A.P) (cut : P E = S.P E)
    (u : D2.Dir) (x : H) :
    S.proj origin (applyDir (mom A r E) u x) = 0 := by
  have link : intertwines S S.W.toLinearIsometry.toContinuousLinearMap S.k :=
    fun _ h v => S.proj_apply h v
  apply S.W.injective
  rw [map_zero]
  apply Lp.ext
  filter_upwards [S.proj_apply meas_origin (applyDir (mom A r E) u x),
    momentum_value r he hp cut link u x,Lp.coeFn_zero ℂ 2 η] with a ha h b
  rw [ha,b]
  by_cases hk : S.k a ∈ origin
  · rw [if_pos hk]
    exact h.trans (by simp [show S.k a = 0 from hk,D2.freq,nullFreq])
  · rw [if_neg hk]
    rfl

theorem Compose.momentum_vacuum (r : EnergyCut (A.P 0) P) (he : 0 < E)
    (Ω : D) (ground : A.P 0 Ω = 0) (fix : ∀ t, 0 < t → P t Ω = (Ω:H))
    (u : D2.Dir) :
    applyDir (mom A r E) u Ω = 0 := by
  have h (d : Bool) (i : Fin 2) := D2.charge_vacuum r Ω ground fix d i he
  have z (a : D1.Vec) : mom A r E a Ω = 0 := by simp [mom,h]
  simp only [applyDir,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply]
  apply Finset.sum_eq_zero
  intro i _
  unfold D1.cart
  split_ifs <;> simp [z]

#print axioms XuGap.Compose.cart_map
#print axioms XuGap.Compose.cart_momentum
#print axioms XuGap.Compose.assemble
#print axioms XuGap.Compose.sum_amplitude
#print axioms XuGap.Compose.sum_frequency
#print axioms XuGap.Compose.momentum_value
#print axioms XuGap.Compose.momentum_origin
#print axioms XuGap.Compose.momentum_vacuum
end XuGap
