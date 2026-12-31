import ChargedWave.Bilinear

/-! The two real eigenchannels in the signed charged basis. No symmetry of the bilinear form is required. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeDag LatticeDag.Flow
open scoped SchwartzMap
open GoT GoT.Theory LatticeGap LatticeDag.BoundsSplit LatticeDag.NameList
open SparseRunning
namespace ChargedWave

structure Readings where
  plus : ℂ
  minus : ℂ
  skew : ℂ

def evaluate (a : Readings) (x y : ℝ) : ℂ :=
  ((x : ℂ) ^ 2 * a.plus + (y : ℂ) ^ 2 * a.minus + (x : ℂ) * y * a.skew) / 4

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

def channels (F : V →ₗ[ℂ] V →ₗ[ℂ] ℂ) (X Y : V) : Readings :=
  ⟨F X X, -(F Y Y), F Y X - F X Y⟩

def evenMode (u : ℝ) (v w : V) : V := (u : ℂ) • (v + w)
def oddMode (u : ℝ) (v w : V) : V := (u : ℂ) • (v - w)

theorem recover_pair (F : V →ₗ[ℂ] V →ₗ[ℂ] ℂ) (v w : V) {u t : ℝ} (hu : u ≠ 0) (ht : t ≠ 0) :
    evaluate (channels F (evenMode u v w) (oddMode t v w)) u⁻¹ t⁻¹ = F v w := by
  simp only [evaluate, channels, evenMode, oddMode, map_smul, map_add, map_sub,
    LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, Complex.ofReal_inv]
  have h : (u : ℂ) ≠ 0 := by exact_mod_cast hu
  have k : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  field_simp
  ring_nf
  rw [inv_pow, inv_pow]
  field_simp
  ring

end ChargedWave

#print axioms ChargedWave.recover_pair
