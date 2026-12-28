import LocalBounds.Continuum
import EnergyUnits

/-!
# The same smooth core in the rescaled theory

Invariance of the smooth domain is proved for the unbounded
Hamiltonian, before restricting to an energy band.
-/
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Continuum

set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}
    {r c e : ℝ}
local notation "OpH" => H →L[ℂ] H

omit [CompleteSpace H] in
theorem stable_subspace (A : H →ₗ.[ℂ] H) {K : Submodule ℂ H}
    (d : K ≤ A.domain) (b : ∀ x : K, A ⟨x,d x.property⟩ ∈ K) :
    K ≤ Hamiltonian.smooth A := by
  intro x hx
  rw [Hamiltonian.smooth_iff]
  intro n
  induction n generalizing x with
  | zero => trivial
  | succ n ih =>
    rw [powerDomain]
    exact ⟨d hx,ih (K.add_mem hx (b ⟨x,hx⟩))⟩

omit [CompleteSpace H] in
theorem same_core (A : H →ₗ.[ℂ] H) (hc : 0 < c) :
    Hamiltonian.smooth ((c:ℂ) • A) = Hamiltonian.smooth A := by
  let B := (c:ℂ) • A
  apply le_antisymm
  · refine stable_subspace A (Hamiltonian.in_domain B) ?_
    intro x
    have hx := Hamiltonian.stable B x
    change (c:ℂ) • A ⟨x,Hamiltonian.in_domain B x.property⟩ ∈ Hamiltonian.smooth B at hx
    have h := (Hamiltonian.smooth B).smul_mem (c:ℂ)⁻¹ hx
    rwa [inv_smul_smul₀ (by exact_mod_cast hc.ne' : (c:ℂ) ≠ 0)] at h
  · refine stable_subspace B (Hamiltonian.in_domain A) ?_
    intro x
    exact (Hamiltonian.smooth A).smul_mem (c:ℂ) (Hamiltonian.stable A x)

def sector (s : Sector D) (hc : 0 < c) : Sector D where
  G := (c:ℂ) • s.G
  self := self s.self hc
  smooth x := by rw [← Hamiltonian.smooth_iff,same_core s.G hc,Hamiltonian.smooth_iff]; exact s.smooth x
  energy := (c:ℂ) • s.energy
  action x := by
    obtain ⟨y,hy,eq⟩ := s.G.mem_graph_iff.mp (s.action x)
    exact (((c:ℂ) • s.G).mem_graph_iff).mpr ⟨y,hy,congrArg (fun z : H => (c:ℂ) • z) eq⟩
  P e := s.P (e/c)
  cut := cut s.cut hc
  exhaust := exhaust s.cut (fun _ _ ha hb => s.nest ha hb) s.exhaust hc
  Ω := s.Ω
  unit := s.unit
  ground := by rw [LinearMap.smul_apply,s.ground,smul_zero]
  unique x h := s.unique x ((smul_eq_zero.mp (show (c:ℂ) • s.energy x = 0 from h)).resolve_left
    (by exact_mod_cast hc.ne'))

theorem positive (hc : 0 < c) (pos : ∀ x : D, 0 ≤ (⟪x,s.energy x⟫_ℂ).re) (x : D) :
    0 ≤ (⟪x,(sector s hc).energy x⟫_ℂ).re := by
  change 0 ≤ (⟪x,(c:ℂ) • s.energy x⟫_ℂ).re
  rw [inner_smul_right,Complex.re_ofReal_mul]
  exact mul_nonneg hc.le (pos x)

def motion (m : Motion s) (hc : 0 < c) : Motion (sector s hc) where
  U x := m.U (c • x)
  zero := by rw [smul_zero,m.zero]
  add x y := by rw [smul_add,m.add]
  unitary x := by rw [m.unitary,smul_neg]
  strong v := (m.strong v).comp (continuous_const.smul continuous_id)
  domain _ := m.domain _
  tr e := EnergyUnits.move (m.tr (e/c)) c
  left e he x v := m.left _ (div_pos he hc) _ v
  right e he x v := m.right _ (div_pos he hc) _ v

theorem column (s : Sector D) (hc : 0 < c) (he : 0 ≤ e) (B : Ops D) :
    (sector s hc).right he ((c:ℂ) • B) = (c:ℂ) • s.right (div_nonneg he hc.le) B := by
  ext v
  rfl

omit [CompleteSpace H] in
theorem hermitian (B : Ops D) (h : B.dagger = B) (c : ℝ) :
    ((c:ℂ) • B).dagger = (c:ℂ) • B := by
  apply Subtype.ext
  apply ((c:ℂ) • B).pair.unique
  intro x y
  change ⟪(c:ℂ) • B.act x,y⟫_ℂ = ⟪x,(c:ℂ) • B.act y⟫_ℂ
  rw [inner_smul_left,inner_smul_right,Complex.conj_ofReal,B.pair x y,h]

def generators (g : Generators m) (hc : 0 < c) : Generators (motion m hc) where
  «π» i := (c:ℂ) • g.π i
  time := by rw [g.time]; rfl
  hermitian i := hermitian _ (g.hermitian i) _
  reduce e he i v := by
    change s.P (e/c) ((c:ℂ) • ((g.π i).act v : H)) =
      (c:ℂ) • ((g.π i).act (s.cut.core (div_pos he hc).le v) : H)
    rw [map_smul,g.reduce _ (div_pos he hc)]
  cone e he i := by
    rw [column s hc he.le,norm_smul (c:ℂ) _,Complex.norm_real,Real.norm_of_nonneg hc.le]
    exact (mul_le_mul_of_nonneg_left (g.cone _ (div_pos he hc) i) hc.le).trans_eq
      (mul_div_cancel₀ _ hc.ne')
  left e he i := by
    rw [column s hc he.le,smul_comm Complex.I,Complex.coe_smul]
    exact at_origin (g.left _ (div_pos he hc) i) c
  right e he i := by
    rw [column s hc he.le,smul_comm (-Complex.I),Complex.coe_smul]
    exact at_origin (g.right _ (div_pos he hc) i) c

#print axioms XuGap.EnergyUnits.stable_subspace
#print axioms XuGap.EnergyUnits.same_core
#print axioms XuGap.EnergyUnits.positive
#print axioms XuGap.EnergyUnits.column
#print axioms XuGap.EnergyUnits.hermitian
end EnergyUnits
end XuGap
