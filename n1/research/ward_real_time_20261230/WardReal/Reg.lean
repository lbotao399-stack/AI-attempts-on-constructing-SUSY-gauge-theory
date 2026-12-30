import WardReal.Bound
import WardReal.Ops
import WardReal.Smear
import Recon.Proof.WedgeTotal

/-! # The commutator between vectors at Euclidean points -/

noncomputable section

open scoped Topology ContDiff SchwartzMap ComplexConjugate InnerProductSpace
open MeasureTheory Filter Set Function Complex GoT GoT.Theory LatticeGap LatticeGap.Xi LatticeDag LatticeDag.Xi LatticeDag.FieldNodes Recon Recon.Wedge Recon.Pairing
open RealFlux (X3 Pt e4 e4L r3 integral_on)

-- This instance on `Pts E k` also applies to `E4`, beside the usual one.
attribute [-instance] SchwartzKernel.instMeasurableSpacePts

namespace WardReal

variable {S : Schwinger} {G : Points} {o : Ops} {M : Mixture}

/-! ## Labels modulo null labels -/

/-- The function in the tube depends only on the labels of the theory. -/
theorem label_eq (B : Built S G o M) {n : ℕ} {L L' : Fin n → Label} (h : ∀ j, M.read (L j) = M.read (L' j)) {z : Fin n → Fin 4 → ℂ} (hz : z ∈ tube n) :
    M.W n L z = M.W n L' z := by
  obtain ⟨x, hx⟩ := exists_later n
  refine euclidUnique n (tube n) tube_open tube_convex (M.W n L) (M.W n L') (B.continues n L).1 (B.continues n L').1 x ?_ ?_ hz
  · exact (mem_tubeP.1 (euclid_memP hx)).1
  · filter_upwards [(later_open n).mem_nhds hx] with y hy
    rw [value_read B L hy.1, value_read B L' hy.1]
    simp only [h]

variable {κ : ℝ → Test} {A : ∀ k, (Fin k → M.T.L) → (Fin k → Fin 4 → ℂ) → M.T.U.smooth} {k m : ℕ}

/-- The scalar products of vectors at complex points, for any choice of lattice labels. -/
theorem pair_value (B : Built S G o M) (hκ : IsHeat κ) (hA : PointField M.T κ A) (V : Fin k → M.T.L) (V' : Fin m → M.T.L) {z : Fin k → Fin 4 → ℂ}
    {z' : Fin m → Fin 4 → ℂ} (hz : z ∈ tubeP k) (hz' : z' ∈ tubeP m) (L : Fin (k + m) → Label)
    (hL : (fun j => M.read (L j)) = Fin.append (fun j => M.T.star (V j.rev)) V') :
    ⟪(A k V z : M.T.H), (A m V' z' : M.T.H)⟫_ℂ = M.W (k + m) L (Fin.append (bra z) z') := by
  have hT : Core M.T := WedgeT.core B.fields B.relativity.spectrum
  have c : ∀ n (U : Fin n → M.T.L), Continues M.T U (M.W n fun j => sec M B.onto (U j)) := fun n U => by
    have := B.continues n fun j => sec M B.onto (U j)
    simpa only [read_sec] using this
  rw [pointPairing M.T hT κ hκ A hA (fun n U => M.W n fun j => sec M B.onto (U j)) c k m V V' z hz z' hz']
  refine label_eq B (fun j => ?_) (pair_tube hz hz')
  rw [read_sec, ← hL]

/-! ## The regulated products -/

theorem up_pt (σ t : ℝ) (x : X3) : Recon.up σ (e4 (t, x)) = pt (t + σ * I) x := by
  funext μ
  refine Fin.cases ?_ (fun j => ?_) μ <;> simp [Recon.up, pt, Fin.succ_ne_zero]

theorem reg_before {z : Fin k → Fin 4 → ℂ} {z' : Fin m → Fin 4 → ℂ} (ε t u : ℝ) (x y : X3) :
    Fin.append (bra z) (PairB.two ε (upAll ε z') (e4 (t, x)) (e4 (u, y))) = cf (bra z) (pt (t + ε * I) x) (pt (u + 2 * ε * I) y) (upAll (3 * ε) z') := by
  refine congrArg (Fin.append (n := m + 1 + 1) (bra z)) ?_
  funext j
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j
  · funext μ
    refine Fin.cases ?_ (fun j => ?_) μ
    · simp [PairB.two, upAll, Recon.up, pt]
    · simp [PairB.two, upAll, Recon.up, pt, Fin.succ_ne_zero]
  · funext μ
    refine Fin.cases ?_ (fun j => ?_) μ
    · simp [PairB.two, upAll, Recon.up, pt]; ring
    · simp [PairB.two, upAll, Recon.up, pt, Fin.succ_ne_zero]
  · funext μ
    by_cases h : μ = 0
    · subst h; simp [PairB.two, upAll]; ring
    · simp [PairB.two, upAll, h]

theorem reg_after {z : Fin k → Fin 4 → ℂ} {z' : Fin m → Fin 4 → ℂ} (ε t u : ℝ) (x y : X3) :
    Fin.append (bra z) (upAll ε (PairB.two ε z' (e4 (u, y)) (e4 (t, x)))) = cf (bra z) (pt (u + 2 * ε * I) y) (pt (t + 3 * ε * I) x) (upAll (3 * ε) z') := by
  refine congrArg (Fin.append (n := m + 1 + 1) (bra z)) ?_
  funext j
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j
  · funext μ
    refine Fin.cases ?_ (fun j => ?_) μ
    · simp [PairB.two, upAll, Recon.up, pt]; ring
    · simp [PairB.two, upAll, Recon.up, pt, Fin.succ_ne_zero]
  · funext μ
    refine Fin.cases ?_ (fun j => ?_) μ
    · simp [PairB.two, upAll, Recon.up, pt]; ring
    · simp [PairB.two, upAll, Recon.up, pt, Fin.succ_ne_zero]
  · funext μ
    by_cases h : μ = 0
    · subst h; simp [PairB.two, upAll]; ring
    · simp [PairB.two, upAll, h]

theorem reg_one {z' : Fin m → Fin 4 → ℂ} (ε u : ℝ) (y : X3) :
    (Fin.cons (Recon.up (2 * ε) (e4 (u, y))) (upAll (2 * ε) (upAll ε z')) : Fin (m + 1) → Fin 4 → ℂ) = Fin.cons (pt (u + 2 * ε * I) y) (upAll (3 * ε) z') := by
  rw [up_pt, upAll_upAll, show 2 * ε + ε = 3 * ε by ring, show ((2 * ε : ℝ) : ℂ) = 2 * ε by push_cast; ring]

theorem bra_euclid (x : Fin k → E4) : bra (euclid x) = euclid fun j => e4 (-(x j.rev) 0, fun l => x j.rev l.succ) := by
  funext j μ
  refine Fin.cases ?_ (fun l => ?_) μ <;> simp [bra, euclid, Fin.succ_ne_zero]

theorem one_cont (σ : ℝ) (z' : Fin m → Fin 4 → ℂ) : Continuous fun y : E4 => (Fin.cons (Recon.up σ y) (upAll σ z') : Fin (m + 1) → Fin 4 → ℂ) := by
  refine continuous_pi fun j => ?_
  refine Fin.cases ?_ (fun j => ?_) j <;> refine continuous_pi fun μ => ?_ <;> simp only [Recon.up, upAll, Fin.cons_zero, Fin.cons_succ] <;> fun_prop

end WardReal
