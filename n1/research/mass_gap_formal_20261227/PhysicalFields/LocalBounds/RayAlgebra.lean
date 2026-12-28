import LocalBounds.RayCharges

/-!
Present the same superalgebra in the spinor frame (z, perp z). The
Hamiltonian stays definitionally fixed, so the original EnergyCut
is used for every spinor and at every scale.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
open Compose UniformGradient
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5500

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} (S : Superalgebra D)
    {z p : Z}
local notation "EndD" => Module.End ℂ D

def Compose.spinBasis (z : Z) (i : Fin 2) : Z := if i = 0 then z else perp z

def Compose.rayMomenta (z : Z) : Fin 4 → EndD :=
  ![S.P 0, ((1:ℂ)/2) • (mixedRay S z (perp z) + mixedRay S (perp z) z),
    (Complex.I/2) • (mixedRay S z (perp z) - mixedRay S (perp z) z),
    mixedRay S z z - S.P 0]

theorem Compose.ray_bispinor (hz : det z (perp z) = 1) (i j : Fin 2) :
    bispinor (rayMomenta S z) i j = mixedRay S (spinBasis z i) (spinBasis z j) := by
  fin_cases i <;> fin_cases j <;> simp [bispinor,rayMomenta,spinBasis]
  · match_scalars <;> ring_nf <;> norm_num [Complex.I_sq]
  · match_scalars <;> ring_nf <;> norm_num [Complex.I_sq]
  · have ht := mixed_trace S hz
    rw [two_smul] at ht
    rw [show S.P 0 - (mixedRay S z z - S.P 0) =
      S.P 0 + S.P 0 - mixedRay S z z by abel,← ht]
    abel

theorem Compose.ray_momentum_comm {U : EndD} (h : ∀ i, Commute (S.P i) U)
    (z : Z) (i : Fin 4) : Commute (rayMomenta S z i) U := by
  fin_cases i
  · exact h 0
  · exact ((mixed_comm S h z (perp z)).add_left (mixed_comm S h (perp z) z)).smul_left _
  · exact ((mixed_comm S h z (perp z)).sub_left (mixed_comm S h (perp z) z)).smul_left _
  · exact (mixed_comm S h z z).sub_left (h 0)

def Compose.rayAlgebra (hz : det z (perp z) = 1) : Superalgebra D where
  dense := S.dense
  P := rayMomenta S z
  Q i := undottedCharge S (spinBasis z i)
  bar i := spinCharge S (spinBasis z i)
  «adj» i := charge_pair S _
  mixed i j := by rw [ray_bispinor S hz]; exact mixed_ray S _ _
  qq i j := equal_chirality S.Q S.qq (bar (spinBasis z i)) (bar (spinBasis z j))
  bb i j := equal_chirality S.bar S.bb (spinBasis z i) (spinBasis z j)
  commQ μ i := ray_momentum_comm S (fun k =>
    ((S.commQ k 0).smul_right _).add_right ((S.commQ k 1).smul_right _)) z μ
  commBar μ i := ray_momentum_comm S (fun k =>
    ((S.commBar k 0).smul_right _).add_right ((S.commBar k 1).smul_right _)) z μ

theorem Compose.ray_hamiltonian (hz : det z (perp z) = 1) :
    (rayAlgebra S hz).P 0 = S.P 0 := rfl

theorem Compose.ray_translation (hz : det z (perp z) = 1) :
    bispinor (rayAlgebra S hz).P 0 0 = vectorGenerator S (direction z) :=
  (ray_bispinor S hz 0 0).trans (mixed_null S z)

variable {P : ℝ → H →L[ℂ] H}

theorem Compose.ray_cut_charges (hz : det z (perp z) = 1)
    (r : EnergyCut (S.P 0) P) {e : ℝ} (he : 0 ≤ e) :
    (rayAlgebra S hz).cutQ r he 0 =
        conj z.1 • S.cutQ r he 0 + conj z.2 • S.cutQ r he 1 ∧
    (rayAlgebra S hz).cutBar r he 0 = z.1 • S.cutBar r he 0 + z.2 • S.cutBar r he 1 :=
  ⟨ContinuousLinearMap.ext fun _ => rfl,ContinuousLinearMap.ext fun _ => rfl⟩

theorem Compose.ray_cut_comm (hz : det z (perp z) = 1)
    (r : EnergyCut (S.P 0) P) {e : ℝ} (he : 0 ≤ e) (T : H →L[ℂ] H)
    (h : ∀ i, Commute T (S.cutQ r he i) ∧ Commute T (S.cutBar r he i)) :
    Commute T ((rayAlgebra S hz).cutQ r he 0) ∧
      Commute T ((rayAlgebra S hz).cutBar r he 0) := by
  rw [(ray_cut_charges S hz r he).1,(ray_cut_charges S hz r he).2]
  exact ⟨((h 0).1.smul_right _).add_right ((h 1).1.smul_right _),
    ((h 0).2.smul_right _).add_right ((h 1).2.smul_right _)⟩

#print axioms XuGap.Compose.ray_bispinor
#print axioms XuGap.Compose.ray_momentum_comm
#print axioms XuGap.Compose.ray_hamiltonian
#print axioms XuGap.Compose.ray_translation
#print axioms XuGap.Compose.ray_cut_charges
#print axioms XuGap.Compose.ray_cut_comm
end XuGap
