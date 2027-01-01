import TargetReconstruction.AverageInputs.Nodes
import TargetReconstruction.VacuumSectors.FromWightman
import Recon.Proof.PointPairing
import Recon.Proof.Tower
import Recon.Proof.PointKernels

namespace TargetReconstruction.Average.Square
open Paper Complex Donor
open scoped InnerProductSpace ComplexConjugate
noncomputable section

variable {n : ℕ}

/-- The reflection about time minus half the shift. -/
def mirror (t : ℝ) (x : Space) := TargetReconstruction.flip x - t • EuclideanSpace.single 3 1

/-- The points of a doubled word, in field order. -/
def joint (t : ℝ) (x y : Fin n → Space) :=
  Fin.append (fun i => mirror t (x i.rev)) y

/-- These configurations are strictly ordered below the reflecting plane. -/
def below (t : ℝ) (n : ℕ) : Set (Fin n → Space) :=
  {y | (∀ i j, i < j → y j 3 < y i 3) ∧ ∀ i, y i 3 < -t / 2}

/-- The donor coordinates after moving the plane to time zero. -/
def z (t : ℝ) (y : Fin n → Space) :=
  LatticeGap.euclid (fun i => !₂[-t / 2 - y i 3, -y i 0, -y i 1, -y i 2])

/-- The shifted configuration varies continuously. -/
theorem continuous_z (t : ℝ) : Continuous (z (n := n) t) := by
  apply Recon.euclid_continuous.comp
  refine continuous_pi fun i => ?_
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp
  refine continuous_pi fun μ => ?_
  fin_cases μ <;> simp <;> fun_prop

/-- The ordering and the upper bound put the configuration in the pointed tube. -/
theorem z_mem {t : ℝ} {y : Fin n → Space} (hy : y ∈ below t n) : z t y ∈ Recon.tubeP n := by
  apply Recon.euclid_memP
  constructor
  · intro i j hij
    simpa using sub_lt_sub_left (hy.1 i j hij) (-t / 2)
  · intro i
    simpa using sub_pos.mpr (hy.2 i)

/-- Undoing the common shift restores the original Euclidean points. -/
theorem unshift (t : ℝ) (y : Fin n → Space) :
    Recon.upAll (t / 2) (z t y) = fun i => toOldC (euclidean y i) := by
  funext i μ
  fin_cases μ <;> simp [Recon.upAll, z, LatticeGap.euclid, toOldC, euclidean]
  ring

/-- On a doubled word the left points are conjugated in reverse order. -/
theorem unshift_joint (t : ℝ) (x y : Fin n → Space) :
    Recon.upAll (t / 2) (Fin.append (fun j μ => conj (z t x j.rev μ)) (z t y)) =
      fun i => toOldC (euclidean (joint t x y) i) := by
  funext i μ
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · fin_cases μ <;> simp [joint, mirror, TargetReconstruction.flip, Recon.upAll, z,
      LatticeGap.euclid, toOldC, euclidean, map_ofNat]
    ring
  · fin_cases μ <;> simp only [Recon.upAll, joint, Fin.append_right, toOldC, euclidean, z, LatticeGap.euclid] <;> simp
    ring

variable {B : GoT.Theory} {κ : ℝ → GoT.Test}
  {A : ∀ k, (Fin k → B.L) → (Fin k → Fin 4 → ℂ) → B.U.smooth}
  {W : ∀ k : ℕ, (Fin k → B.L) → (Fin k → Fin 4 → ℂ) → ℂ}

/-- Uniqueness identifies the given continuation with the translation invariant vacuum component. -/
theorem components (hb : Recon.Core B) (hk : Recon.IsHeat κ) (ha : Recon.PointField B κ A)
    (hw : ∀ k v, LatticeGap.Continues B v (W k v)) (v : Fin n → B.L) :
    (∀ q ∈ Recon.tubeP n, W n v q = ⟪(B.Ω : B.H), (A n v q : B.H)⟫_ℂ) ∧
    ∀ q ∈ LatticeGap.tube n, ∀ s : ℝ, W n v (Recon.upAll s q) = W n v q := by
  obtain ⟨F, hf, h1, h2⟩ := Recon.boundary B hb κ hk A ha n v
  have e := LatticeGap.continues_unique (hw n v) hf
  refine ⟨fun q hq => (e (Recon.mem_tubeP.mp hq).1).trans (h1 q hq), fun q hq s => ?_⟩
  exact (e (Recon.shift_tube hq ((s : ℂ) * I))).trans ((h2 q hq s).trans (e hq).symm)

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- Point vectors realize both the single and doubled kernels in the given theory. -/
theorem vectors {o : Ops V} {T : Theory V} (h : Wightman o T) (r : Regular T)
    (t : ℝ) (v : Fin n → V) :
    ∃ F : (Fin n → Space) → T.H, ContinuousOn F (below t n) ∧
      (∀ y ∈ below t n, T.continued v (euclidean y) = ⟪T.vacuum, F y⟫_ℂ) ∧
      ∀ x ∈ below t n, ∀ y ∈ below t n,
        T.continued (Fin.append (fun i => o.star (v i.rev)) v) (euclidean (joint t x y)) =
          ⟪F x, F y⟫_ℂ := by
  obtain ⟨U, Ω, φ, W, old, e⟩ := fromWightman V o T h r
  rw [e]
  have hb := Recon.Core.of_fields old.fields old.spectrum
  obtain ⟨κ, hk, _⟩ := Recon.pointKernels
  obtain ⟨A, ha, _⟩ := Recon.pointVectors Recon.tower Recon.pointKernels _ hb κ hk
  have hw {k : ℕ} (l : Fin k → V) := components hb hk ha old.continues l
  refine ⟨fun y => (A n v (z t y) : T.H), ?_, ?_, ?_⟩
  · exact (ha.cont n v).comp (continuous_z t).continuousOn fun _ hy => z_mem hy
  · intro y hy
    change W n v (fun i => toOldC (euclidean y i)) = _
    rw [← unshift t y, (hw v).2 _ (Recon.mem_tubeP.mp (z_mem hy)).1]
    exact (hw v).1 _ (z_mem hy)
  · intro x hx y hy
    let u := Fin.append (fun i => o.star (v i.rev)) v
    change W (n + n) u (fun i => toOldC (euclidean (joint t x y) i)) = _
    rw [← unshift_joint]
    refine ((hw u).2 _ (Recon.Pairing.pair_tube (z_mem hx) (z_mem hy)) (t / 2)).trans ?_
    exact (Recon.pointPairing _ hb κ hk A ha W old.continues n n v v _ (z_mem hx) _ (z_mem hy)).symm

end
end TargetReconstruction.Average.Square
