import ApartDensity
import ApartPull
import ApartKernel
import ApartFactor
import LocalSwitch
import ApartChart

/-!
# The exact complex four-line expansion of the unmarked terminal vector
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {u v : Fields n}

open MeasureTheory Filter Topology
open scoped ENNReal
variable {S : MagneticScales} {b : Micro S}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
local instance (b : Micro S) : NeZero b.side := ⟨(micro_side b).ne'⟩
variable [NeZero m] {a : 2 < m} {i j : FlatSite m} {C D : ℝ}
variable {t : PrimaryHistory} {σ : HistoryScale}
variable {p : PatchChoice} {R J r e y : ℝ}
variable {v₀ : Chosen p S σ.provider.ceiling σ.provider.a r J R e}
variable {U : Config S.n} {h : TaylorHistory t σ} {side : t.side t.depth = S.n}
variable {d : ℕ}

variable {H : Paths b.side S.n} [MeasurableSpace H.past] {P : record H}
variable {Z : Chain b.side S.n} {X : Density S.n}

theorem recover_held (A : historyLaw H) (q : H.matchesChain Z)
    (c : correct P) (p : seen P) (w : boundedRecord P)
    (f : H.tilted Z (vacuum b) X) (l : Fin 4 → RootColor S.n) (V : Config S.n) :
    twinRead (l 0) (l 1) (l 2) (l 3) (X.v V) = signedHeld b A P l V := by
  haveI := A.finite_at V q
  have t := split_seen A p l V
  obtain ⟨C,e⟩ := split_ceiling w
  apply all_phases (A.atPoint V) _ _ t C (e l V)
  intro z r
  have m : Measurable (fun a => ENNReal.ofReal ((z * splitDensity b P l V a).re + r)) :=
    ((Complex.measurable_re.comp (measurable_const.mul t)).add measurable_const).ennreal_ofReal
  rw [A.real_at V q,←A.held V _ m,←twin_point]
  have g := f (fun j => pointRow (l j)) z r V
  simp only [shiftedReading,fourPhase,point_field] at g
  refine g.trans (H.mono V fun a => le_of_eq ?_)
  have E (j : Fin 4) : waveField (H.back V a (pointRow (l j))) 0 = matrixRows P V a (l j) :=
    c.rows V a (l j)
  simp only [splitDensity,E]

theorem Schedule.original_four (z : Schedule t σ) (h : TaylorHistory t σ)
    (first : t.side 0 = b.side) (side : t.side t.depth = S.n) (odd : Odd σ.L)
    [MeasurableSpace (z.paths h first side).past] (A : historyLaw (z.paths h first side))
    (w : seen (z.product h first side (z.initial h))) (l : Fin 4 → RootColor S.n) (V : Config S.n) :
    twinRead (l 0) (l 1) (l 2) (l 3) ((z.result h first side (vacuum b)).v V) =
      signedHeld b A (z.product h first side (z.initial h)) l V :=
  recover_held A (z.path_marginal h first side) (z.original_correct h first side)
    w (z.original_cost h first side odd).bounded (z.tilted_end h first side (vacuum b)) l V

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.recover_held
#print axioms XuGap.MagneticGrid.Centered.Schedule.original_four

/-!
# Domination by the unaltered positive magnetic source at a held field
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {u v : Fields n}

open MeasureTheory Filter Topology
open scoped ENNReal
variable {S : MagneticScales} {b : Micro S}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
local instance (b : Micro S) : NeZero b.side := ⟨(micro_side b).ne'⟩
variable [NeZero m] {a : 2 < m} {i j : FlatSite m} {C D : ℝ}
variable {t : PrimaryHistory} {σ : HistoryScale}
variable {p : PatchChoice} {R J r e y : ℝ}
variable {v₀ : Chosen p S σ.provider.ceiling σ.provider.a r J R e}
variable {U : Config S.n} {h : TaylorHistory t σ} {side : t.side t.depth = S.n}
variable {d : ℕ}

variable {H : Paths b.side S.n} {P : record H} {Z : Chain b.side S.n}
    {l : Fin 4 → RootColor S.n}

def wellPlaced (d : ℕ) (i j : FlatSite m) (l : Fin 4 → RootColor n) [NeZero n] :=
  fourInside d (inside m) (sampleProfile i n) (sampleProfile j n) (l 0) (l 1) (l 2) (l 3)

theorem split_bare (a : 2 < m) (l : Fin 4 → RootColor S.n) (V : Config S.n)
    (w : wellPlaced d i j l) (z : H.past) (p : fitsRows b i C (matrixRows P V z))
    (g : fitsRows b j D (matrixRows P V z)) :
    ‖splitDensity b P l V z‖ ≤ (2*C*D*Real.exp (-b.u)) * (b.meshColumn a i j).density (H.source V z) := by
  let U := H.source V z
  have s := split_fine U (fun k => mesh_nonneg a (meshPoint i) (unitSite k))
    (fun k => mesh_nonneg a (meshPoint j) (unitSite k))
    (p _ w.1) (p _ w.2.1) (g _ w.2.2.1) (g _ w.2.2.2.1)
  have e := mul_nonneg (Real.exp_pos (-b.u)).le (gauge_positive b.β U)
  rw [split_density_eq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg e]
  refine (mul_le_mul_of_nonneg_left s e).trans_eq ?_
  rw [mul_left_comm, mul_assoc (Real.exp _), ←mul_assoc]
  rfl

variable [MeasurableSpace H.past]

theorem signed_bare (a : 2 < m) (A : historyLaw H) (q : H.matchesChain Z) (V : Config S.n)
    (w : wellPlaced d i j l) (p : ∀ z, fitsRows b i C (matrixRows P V z))
    (g : ∀ z, fitsRows b j D (matrixRows P V z)) :
    ‖signedHeld b A P l V‖ ≤ 2*C*D*atTerminal Z (b.meshColumn a i j) V := by
  obtain ⟨h,r⟩ := A.scalar V q _ (density_meas (b.meshColumn a i j))
    (density_integrable _) (density_nonneg _)
  refine (norm_integral_le_of_norm_le (h.const_mul (2*C*D*Real.exp (-b.u)))
    (Eventually.of_forall fun z => split_bare a l V w z (p z) (g z))).trans_eq ?_
  rw [integral_const_mul,r,atTerminal]
  ring

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.split_bare
#print axioms XuGap.MagneticGrid.Centered.signed_bare
