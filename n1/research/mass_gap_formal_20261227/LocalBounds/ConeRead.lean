import LocalBounds.Momenta
import LocalBounds.Shell
import LocalBounds.Axial

/-!
# The null-cone read for the actual D12 family

The only extra spectral datum is an isometric reading of the null
subspace intertwining the same PVM. The axial amplitude and the full
profile are constructed, including the cutoff and both Fourier factors.
The two arbitrary probe directions use the same representative at each
fixed band. A covariance statement is not used for this construction.
-/
noncomputable section
open Filter Topology Set MeasureTheory Classical
open scoped InnerProductSpace
namespace XuGap
open Spectral Compose D12.Canonical
open Continuum (Fields Sector Motion Generators Charges Currents Ops hookTests Packet)
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 6000

variable {H X Z Y Λ V τ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [MeasurableSpace X] {η : Measure X} {S : Model H η}
    [MeasurableSpace Z] {μ : Measure Z} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {W : H →L[ℂ] Lp Y 2 μ} {k : Z → Four} {E : ℝ}

theorem Compose.fibre_norm (v : Lp Y 2 μ) :
    ENNReal.ofReal (‖v‖^2) = ∫⁻ z, ENNReal.ofReal (‖v z‖^2) ∂μ := by
  have hi := (Lp.memLp v).norm.integrable_sq
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun _ => sq_nonneg _))]
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),L2.inner_def,
    ← integral_re (L2.integrable_inner _ _)]
  simp only [inner_self_eq_norm_sq]

def Compose.readProfile (E : ℝ) (n : ℕ) (p : Four) : ℂ :=
  if p.1 ≤ E then shellProfile E n p else 0

variable [CompleteSpace H] [AddCommGroup V] [Module ℂ V]
    {U : Submodule ℂ H} {s : Sector U} {m : Motion s} {g : Generators m}
    {φ : Fields m hookTests Λ} {q : Charges g φ.grade}
    {M : PointMultiplet q.physical V τ}

theorem Compose.right_fixed (g : Generators m) (B : Boosts S)
    (action : ∀ x, m.U x = S.U (-x)) (he : 0 < E) (x : Spacetime) :
    (B.tr E).R x s.Ω = (s.Ω:H) := by
  have hx := ground_fixed g x
  rw [action,Model.U,map_neg] at hx
  have hl : S.P E s.Ω = (s.Ω:H) := by rw [← physical_cut g B action he.le,s.fix he.le]
  change S.L E (-Spectral.split x) s.Ω = _
  rw [Model.L,ContinuousLinearMap.add_apply,ContinuousLinearMap.mul_apply,hl,
    ContinuousLinearMap.sub_apply,hx,ContinuousLinearMap.one_apply,sub_self,zero_add]

variable [SigmaFinite μ]

theorem Compose.current_value (C : Currents φ) (a : Packet)
    {encode : Hook.S → τ} {T : D1.Vec → D1.Vec → V}
    (raw : PhysicalHook.Primaries M C encode T)
    (B : Boosts S) (agree : ∀ t, 0 < t → m.tr t = B.tr t)
    (link : intertwines S W k) (hk : Measurable k)
    (read : ℝ → V →ₗ[ℂ] D2.Op H)
    {he : 0 < E} (F : D1.RealSmears M q.cut he.le)
    (same : F.read = read E) (test : ∀ n, F.test n = encode (a.probe hookTests n))
    (n : ℕ) (w : D2.Dir) :
    ∀ᵐ z ∂μ, W ((family M q.cut read m.tr true n E).U w s.Ω) z =
      readProfile E n (k z) • D2.amplitude (axialAmp C W k z) w := by
  have action := full_action B agree
  have cut (t : ℝ) (ht : 0 < t) := physical_cut g B action ht.le
  let A (b : D1.Vec) := D12.bandFilter (m.tr E) true E n (read E (D1.J M b))
  have h (i : Fin 4) : ∀ᵐ z ∂μ, W (D1.cart A i s.Ω) z =
      readProfile E n (k z) • axialAmp C W k z (Hook.e i) := by
    unfold A
    rw [← cart_map,← cart_map,agree _ he,← same,axial_band (he := he) C a raw F test]
    filter_upwards [shell_value link hk B (right_fixed g B action he)
      n (Hook.sg i • (φ.point (C.axial i)).block E),axial_value C link cut he i] with z hz hi
    refine hz.trans ?_
    change shellProfile E n (k z) • W (axialColumn C i E) z = _
    rw [hi]
    by_cases b : (k z).1 ≤ E <;> simp [readProfile,b]
  filter_upwards [assemble W A s.Ω
    (f := fun z i => readProfile E n (k z) • axialAmp C W k z (Hook.e i)) h w] with z hz
  refine hz.trans ?_
  rw [← sum_amplitude,Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

theorem Compose.cone_read (C : Currents φ) (a : Packet)
    {encode : Hook.S → τ} {T : D1.Vec → D1.Vec → V}
    (raw : PhysicalHook.Primaries M C encode T)
    (B : Boosts S) (agree : ∀ t, 0 < t → m.tr t = B.tr t)
    (link : intertwines S W k) (hk : Measurable k)
    (norm : ∀ v, ‖W v‖ = ‖S.proj nullPart v‖)
    (read : ℝ → V →ₗ[ℂ] D2.Op H)
    {he : 0 < E} (F : D1.RealSmears M q.cut he.le)
    (same : F.read = read E) (test : ∀ n, F.test n = encode (a.probe hookTests n))
    (n : ℕ) :
    Nonempty (D2.Read μ (nullFreq ∘ k) (axialAmp C W k) (spectral_split B) s.Ω
      (family M q.cut read m.tr true n E)) := by
  have action := full_action B agree
  have hp : S.Coordinates q.physical.P := B.coordinates (generated_by g action)
  have cut := physical_cut g B action he.le
  refine ⟨⟨readProfile E n ∘ k,
    momentum_vacuum q.cut he s.Ω (by rw [q.time]; exact s.ground) (fun _ ht => s.fix ht.le),
    momentum_origin q.cut he.le hp cut,?_⟩⟩
  let b := family M q.cut read m.tr true n E
  let y (u w : D2.Dir) := b.M u (b.U w s.Ω)
  have value (u w : D2.Dir) :
      ∀ᵐ z ∂μ, W (y u w) z = readProfile E n (k z) •
        (D2.freq (nullFreq (k z)) u • D2.amplitude (axialAmp C W k z) w) := by
    filter_upwards [momentum_value q.cut he.le hp cut link u (b.U w s.Ω),
      current_value (he := he) C a raw B agree link hk read F same test n w] with z h₁ h₂
    refine h₁.trans ?_
    change W (b.U w s.Ω) z = _ at h₂
    rw [h₂]
    by_cases h : (k z).1 ≤ E
    · rw [if_pos h,smul_comm]
    · simp [h,readProfile]
  intro v w u t c
  change ENNReal.ofReal (‖S.proj nullPart (y v w + c • y u t)‖^2) = _
  rw [← norm,fibre_norm]
  apply lintegral_congr_ae
  rw [map_add,map_smul]
  filter_upwards [Lp.coeFn_add (W (y v w)) (c • W (y u t)),Lp.coeFn_smul c (W (y u t)),
    value v w,value u t] with z ha hc hv hu
  rw [ha,Pi.add_apply,hc,Pi.smul_apply,hv,hu,smul_comm c,← smul_add]
  rfl

#print axioms XuGap.Compose.fibre_norm
#print axioms XuGap.Compose.right_fixed
#print axioms XuGap.Compose.current_value
#print axioms XuGap.Compose.cone_read
end XuGap
