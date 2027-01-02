import Cutoff.Frame
import Cutoff.Pairing

/-! # The adjoint pairing intertwines every Wilson shift and its spectral projection -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

open YM.Lattice YM.CF.Lat YM.CF.SU
attribute [local instance] opCStarAlgebra
variable {N : ℕ+}

theorem hop_exact (V : Bkg N) (k : Site N) (v : Site N → Lat.Vect) (i : YM.Axis) :
    Lat.shift matter V k i * Cfield v = Cfield v * cc (Lat.shift matter V k i) := by
  unfold Cfield Lat.shift
  rw [jump_cc,jump_mul,jump_mul,Equiv.refl_trans,Equiv.trans_refl]
  congr 1
  funext x
  exact hop_mult (v (x+step i)) x V k i

lemma occupied_frame {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (W : WilsonFrame n) (G : UNI n) (p : Safe W.H)
    (t : ∀ i, W.T i * G.val = G.val * cc (W.T i))
    (a : ∀ i, W.gamma i * G.val = G.val * cc (W.gamma i))
    (d : W.chir * G.val = G.val * cc W.chir) :
    projector W.H * G.val = G.val * (projector W.H)ᵀ := by
  have j (i : YM.Axis) : skewError G (W.inc i) 0 := by
    have y : skewError G (W.T i) 0 := by
      unfold skewError
      rw [t,sub_self,norm_zero]
    have b := (skewError.one G).diff (skewError.half (y.add y.orth))
    have r := (skewError.half (y.diff y.orth)).times (a i) (W.gamma_norm i)
    have x := b.add r
    simp only [zero_add] at x
    exact x
  have f := (skewError.one G).neg.add (skewError.collect _ j)
  have r := f.times d W.chir_norm
  have z := (p.antiunitary G).trans (mul_le_mul_of_nonneg_left r (by norm_num))
  simp only [mul_zero,zero_add] at z
  unfold cc at z
  rw [p.projection.isSelfAdjoint.star_eq] at z
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm z (norm_nonneg _)))

theorem occupied_exact (V : Bkg N) (k : Site N) (v : Site N → Lat.Vect)
    (hv : ∀ i, ‖v i‖ = 1) (hp : PlaqBound matter V (1/60)) :
    projector (frame matter V k).H * Cfield v = Cfield v * (projector (frame matter V k).H)ᵀ := by
  exact occupied_frame (frame matter V k) ⟨Cfield v,C_unit v hv⟩ (band matter V k hp)
    (hop_exact V k v) (fun i => inter_spin v _ (spinJ_inter i)) (inter_spin v _ spinJ_grading)

end Paper.CutComparison
end

/-! ## Both planes preserve the same pairing in the flow coordinates -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

open YM.Lattice YM.CF.Lat YM.CF.Index.Section YM.CF.Tulip YM.CF.Dial YM.CF.Cube YM.CF.SU
variable {N : ℕ+}

lemma port_transpose (M : Op (Model N)) : (love N M)ᵀ = love N Mᵀ := rfl

lemma reference_intertwine (v : Site N → Lat.Vect) :
    tickA N * spotC v = spotC v * (tickA N)ᵀ := by
  change love N (cutM (upperP N)) * love N (Cfield v) =
    love N (Cfield v) * (love N (cutM (upperP N)))ᵀ
  rw [port_transpose,self_t,← map_mul,← map_mul,(onsite_ref v).eq]

lemma spot_unit (v : Site N → Lat.Vect) (hv : ∀ i, ‖v i‖ = 1) :
    spotC v ∈ unitary _ := by
  change love N (Cfield v) ∈ unitary _
  have j := C_unit v hv
  constructor
  · rw [← map_star,← map_mul,j.1,map_one]
  rw [← map_star,← map_mul,j.2,map_one]

theorem occupied_intertwine (j : ℕ) (M : Male) (m : M.val = 1)
    (U : GaugeField (N*2)) (h : Regular (fermionLinks U)) (v : Site N → Lat.Vect)
    (hv : ∀ i, ‖v i‖ = 1) :
    spar j M (fun e => toE (U e)) * spotC v =
      spotC v * (spar j M (fun e => toE (U e)))ᵀ := by
  let V := fun e => toE (U e)
  have w : Regular (fun e => ofE (links V e)) := (links_is U).symm ▸ h
  have g := (same_guard _).mpr w
  rw [spar,funde,if_pos m,dome_kernel,oriented_love (band _ _ _ g)]
  change _ * love N (Cfield v) = love N (Cfield v) * _
  rw [port_transpose,← map_mul,← map_mul,occupied_exact _ _ _ hv g]

end Paper.CutComparison
end

/-! ## The actual oriented massless vacuum coefficient -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

open YM.Lattice YM.CF.Lat YM.CF.Index.Section YM.CF.Tulip YM.CF.Dial YM.CF.Cube YM.CF.SU
variable {N : ℕ+}

theorem cone_sea (j : ℕ) (M : Male) (m : M.val = 1)
    (U : GaugeField (N*2)) (h : Regular (fermionLinks U)) (x : Stun N) :
    Sea (spar j M (fun e => toE (U e))) (coneP j M (fun e => toE (U e)) x) :=
  let v := hook x ∘ node
  let hv : ∀ i, ‖v i‖ = 1 := fun _ => hookN ..
  paired_sea (occupied_plane j M m U h) (occupied_intertwine j M m U h v hv)
    (spot_unit v hv) (starC v hv)

theorem oriented (k : Lattice N) (j : ℕ) (M : Male) (m : M.val = 1)
    (U : GaugeField (N*2)) (h : Regular (fermionLinks U)) (x : Stun N) :
    gluinoIntegral k (fermionLinks U) 0 0 =
      inner ℂ (mateK N) (coneP j M (fun e => toE (U e)) x) := by
  let v := hook x ∘ node
  have hv : ∀ i, ‖v i‖ = 1 := fun _ => hookN ..
  rw [amplitude k j M m U h (cone_sea j M m U h x),← constB v hv]
  exact inner_oriented reference_plane (occupied_plane j M m U h) (reference_intertwine v)
    (occupied_intertwine j M m U h v hv) (spot_unit v hv) (starC v hv)

lemma independent (j l : ℕ) (M : Male) (V : Bkg (More N)) (x y z w : Stun N) :
    openC j l M V x y = openC j l M V z w := by
  have a : Dial.post (Dial.couple V x y) = Dial.post (Dial.couple V z w) := rfl
  rw [openC,a]; rfl

end Paper.CutComparison
end
