import LocalBounds.PhysicalHook
import LocalBounds.Transport

/-!
# A single amplitude for the unfiltered axial field

The definition takes an integer ceiling on the spectral label. The
restriction identity and the vacuum show it gives the right value at
every positive cutoff. A countable family of null sets is used for
each fixed cutoff. No point field is applied to the vacuum at infinite
energy and no uniform exceptional set in the cutoff is assumed.
-/
noncomputable section
open Filter Topology MeasureTheory Set Classical
open scoped InnerProductSpace
namespace XuGap
open Spectral Compose
open Continuum (Fields Sector Motion Generators Charges Currents Ops hookTests Packet)
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 160000

variable {H X Z Y Λ V τ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [MeasurableSpace X] {η : Measure X} {S : Model H η}
    [MeasurableSpace Z] {μ : Measure Z} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {W : H →L[ℂ] Lp Y 2 μ} {k : Z → Four} {E : ℝ}

def Compose.bandLabel (p : Four) := ⌈p.1⌉₊
def Compose.level (n : ℕ) : ℝ := n + 1

theorem Compose.level_pos (n : ℕ) : 0 < level n := by unfold level; positivity

theorem Compose.level_large (p : Four) : p.1 ≤ level (bandLabel p) :=
  (Nat.le_ceil p.1).trans (by unfold level bandLabel; linarith)

def Compose.packetValue (W : H →L[ℂ] Lp Y 2 μ) (k : Z → Four)
    (y : ℝ → H) (z : Z) : Y := W (y (level (bandLabel (k z)))) z

theorem Compose.coherent_value (link : intertwines S W k) {y : ℝ → H}
    (nest : ∀ a b, 0 < a → a ≤ b → y a = S.P a (y b)) (he : 0 < E) :
    ∀ᵐ z ∂μ, W (y E) z = if (k z).1 ≤ E then packetValue W k y z else 0 := by
  have r (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
      ∀ᵐ z ∂μ, W (y a) z = if (k z).1 ≤ a then W (y b) z else 0 := by
    rw [nest _ _ ha hab]
    exact link (low a) (measurableSet_le measurable_fst measurable_const) _
  have h (n : ℕ) :
      ∀ᵐ z ∂μ, bandLabel (k z) = n →
        W (y E) z = if (k z).1 ≤ E then W (y (level n)) z else 0 := by
    rcases le_total E (level n) with he'|he'
    · filter_upwards [r E _ he he'] with z hz _
      exact hz
    · filter_upwards [r _ E (level_pos n) he'] with z hz hn
      have t := level_large (k z)
      rw [hn] at t
      rw [if_pos t] at hz
      rw [if_pos (t.trans he'),hz]
  filter_upwards [ae_all_iff.mpr h] with z hz
  exact hz _ rfl

variable [CompleteSpace H] [AddCommGroup V] [Module ℂ V]
    {U : Submodule ℂ H} {s : Sector U} {m : Motion s} {g : Generators m}
    {φ : Fields m hookTests Λ} {q : Charges g φ.grade}
    {A : Superalgebra U} {M : PointMultiplet A V τ} {r : EnergyCut (A.P 0) s.P}

/-- Recover the Cartesian *lower* axial current from the upper-index
primary field at the fixed compactly supported packet. -/
theorem Compose.axial_band (C : Currents φ) (a : Packet)
    {encode : Hook.S → τ} {T : D1.Vec → D1.Vec → V}
    (raw : PhysicalHook.Primaries M C encode T) {he : 0 < E}
    (F : D1.RealSmears M r he.le)
    (test : ∀ n, F.test n = encode (a.probe hookTests n)) (i : Fin 4) :
    F.read (D1.cart (D1.J M) i) = Hook.sg i • (φ.point (C.axial i)).block E := by
  refine match_band (hd := he) F _ ((φ.represents (C.realJ i)).smul (Hook.sg i)) a ?_
  intro n
  rw [test]
  exact raw.axial _ (a.valid hookTests n) i

def Compose.axialColumn (C : Currents φ) (i : Fin 4) (t : ℝ) : H :=
  (Hook.sg i • (φ.point (C.axial i)).block t) s.Ω

def Compose.axialVector (C : Currents φ) (t : ℝ) : D2.V →L[ℝ] H :=
  tangent (fun i => axialColumn C i t)

def Compose.axialAmp (C : Currents φ) (W : H →L[ℂ] Lp Y 2 μ) (k : Z → Four)
    (z : Z) : D2.V →L[ℝ] Y :=
  tangent (fun i => packetValue W k (axialColumn C i) z)

theorem Compose.axial_nest (C : Currents φ) (i : Fin 4) {t b : ℝ}
    (ht : 0 < t) (htb : t ≤ b) :
    axialColumn C i t = s.P t (axialColumn C i b) := by
  simp only [axialColumn,(φ.point (C.axial i)).restrict ht htb,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,s.fix ht.le]
  rw [← Complex.coe_smul,← Complex.coe_smul,map_smul]

theorem Compose.axial_value (C : Currents φ) (link : intertwines S W k)
    (cut : ∀ t, 0 < t → s.P t = S.P t) (he : 0 < E) (i : Fin 4) :
    ∀ᵐ z ∂μ, W (axialColumn C i E) z =
      if (k z).1 ≤ E then axialAmp C W k z (Hook.e i) else 0 := by
  have h : ∀ t b, 0 < t → t ≤ b → axialColumn C i t = S.P t (axialColumn C i b) :=
    fun _ _ ht htb => by rw [← cut _ ht]; exact axial_nest C i ht htb
  simpa only [axialAmp,tangent_apply,Hook.e,Pi.single_apply,ite_smul,one_smul,zero_smul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true] using coherent_value link h he

theorem Compose.axial_direction (C : Currents φ) (link : intertwines S W k)
    (cut : ∀ t, 0 < t → s.P t = S.P t) (he : 0 < E) (v : D2.V) :
    ∀ᵐ z ∂μ, W (axialVector C E v) z = if (k z).1 ≤ E then axialAmp C W k z v else 0 := by
  let y (i : Fin 4) := v i • axialColumn C i E
  have h (i : Fin 4) : ∀ᵐ z ∂μ, W (y i) z =
      v i • (if (k z).1 ≤ E then packetValue W k (axialColumn C i) z else 0) := by
    have hl : ∀ t b, 0 < t → t ≤ b → axialColumn C i t = S.P t (axialColumn C i b) :=
      fun _ _ ht htb => by rw [← cut _ ht]; exact axial_nest C i ht htb
    unfold y
    rw [← Complex.coe_smul,map_smul]
    filter_upwards [Lp.coeFn_smul (v i:ℂ) (W (axialColumn C i E)),
      coherent_value link hl he] with z a b
    rw [a,Pi.smul_apply,b,Complex.coe_smul]
  rw [axialVector,tangent_apply]
  filter_upwards [lp_sum W y Finset.univ,ae_all_iff.mpr h] with z a b
  refine a.trans ((Finset.sum_congr rfl (fun i _ => b i)).trans ?_)
  by_cases hz : (k z).1 ≤ E <;> simp [hz,axialAmp,tangent_apply]

#print axioms XuGap.Compose.level_pos
#print axioms XuGap.Compose.level_large
#print axioms XuGap.Compose.coherent_value
#print axioms XuGap.Compose.axial_band
#print axioms XuGap.Compose.axial_nest
#print axioms XuGap.Compose.axial_value
#print axioms XuGap.Compose.axial_direction
end XuGap
