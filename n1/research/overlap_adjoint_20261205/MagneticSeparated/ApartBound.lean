import ApartHeld

/-!
# One held estimate returns the physical magnetic pair without joined coincidences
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

variable {H : Paths b.side S.n} [MeasurableSpace H.past] {P Q : record H}
variable {Z : Chain b.side S.n} {X : Density S.n} {B : ℝ}

omit [MeasurableSpace H.past] in
theorem paidRows.fits {d K : ℝ} (p : paidRows Q d (K*b.mass)) (s : interiorSafe m d)
    (V : Config S.n) (z : H.past) (i : FlatSite m) :
    fitsRows b i (K/(inside m/2)) (matrixRows Q V z) := by
  obtain ⟨r,u,_,w⟩ := (p V z).accepted s i i
  have t := half_pos (inside_pos m)
  exact fits_of_support t r u (fun j => (w j).trans_eq (by
    rw [div_mul_eq_mul_div,div_mul_cancel₀ _ t.ne']))

def comparisonAt (b : Micro S) {H : Paths b.side S.n} [MeasurableSpace H.past]
    (A : historyLaw H) (P Q : record H) (V : Config S.n)
    (d : ℕ) (i j : FlatSite m) (ε : ℝ) :=
  ∀ l, wellPlaced d i j l →
    ‖signedHeld b A P l V - signedHeld b A Q l V‖ ≤ ε

theorem placed_margin {q : U ∈ patch (center v₀.terminal) ((S.n:ℝ)⁻¹^4)}
    (g : StableMesh (σ:=σ) v₀ a i j) (budget : 3 ≤ J)
    (away : separateCells i j) (wide : buffers (σ:=σ) v₀ m d)
    (c : unmarkedAt h side v₀ q (X.v U))
    (A : historyLaw H) (matches₀ : H.matchesChain Z) (corr : correct P) (w : seen P)
    (r : boundedRecord P) (f : H.tilted Z (vacuum b) X)
    (vp : ∀ z, fitsRows b i C (matrixRows Q U z))
    (vq : ∀ z, fitsRows b j D (matrixRows Q U z))
    (test : comparisonAt b A P Q U d i j (X.read U)) :
    X.read U < 2*C*D*atTerminal Z (b.meshColumn a i j) U := by
  obtain ⟨k,k',l,l',u,v⟩ := unmarkedAt.separated g budget away wide c
  let s : Fin 4 → RootColor S.n := ![k,k',l,l']
  have m : wellPlaced d i j s := u
  have j₀ : 2*X.read U < ‖signedHeld b A P s U‖ := by
    rw [←recover_held A matches₀ corr w r f s U]
    exact v
  have t := (norm_sub_norm_le (signedHeld b A P s U) (signedHeld b A Q s U)).trans (test s m)
  exact lt_of_lt_of_le (by linarith only [j₀,t] : X.read U < ‖signedHeld b A Q s U‖)
    (signed_bare a A matches₀ U m vp vq)

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.paidRows.fits
#print axioms XuGap.MagneticGrid.Centered.placed_margin

/-!
# The physical lower bound from one held signed comparison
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

variable {z : Schedule t σ} {first : t.side 0 = b.side}
variable {q : U ∈ patch (center v₀.terminal) ((S.n:ℝ)⁻¹^4)} {B : ℝ}

theorem return_four (g : StableMesh (σ:=σ) v₀ a i j) (budget : 3 ≤ J)
    (away : separateCells i j) (wide : buffers (σ:=σ) v₀ m d)
    (c : unmarkedAt h side v₀ q ((z.result h first side (vacuum b)).v U))
    (cap : z.endsBelow y) (N : t.depth = b.N) (L : σ.L = b.L)
    (good : 0 < b.vac.integral) (parity : Even b.side)
    [MeasurableSpace (z.paths h first side).past] (A : historyLaw (z.paths h first side))
    (w : seen (z.product h first side (z.initial h)))
    (Q : record (z.paths h first side)) (hc : 0 < C)
    (vp : ∀ x, fitsRows b i C (matrixRows Q U x))
    (vq : ∀ x, fitsRows b j C (matrixRows Q U x))
    (test : comparisonAt b A (z.product h first side (z.initial h)) Q U d i j
      ((z.result h first side (vacuum b)).read U)) :
    comparisonFloor S m C C 2 y ≤ (b.meshReading i j).re ∧ (b.meshReading i j).im = 0 := by
  have odd : Odd σ.L := by rw [L,Micro.L]; exact (by decide : Odd 3).pow
  have r := placed_margin g budget away wide c A (z.path_marginal h first side)
    (z.original_correct h first side) w (z.original_cost h first side odd).bounded
    (z.tilted_end h first side (vacuum b)) vp vq test
  obtain ⟨n,P,T,x,hx,le,last⟩ := z.final_step first side (N.symm ▸ b.depth) cap
  rw [z.through_vacuum h first side,last] at r
  have f : 2/(4*C*C) * atTerminal (T.step (P.bond hx)) b.vac U ≤
      atTerminal (T.step (P.bond hx)) (b.meshColumn a i j) U := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [r]
  rw [mesh_physical_read a i j parity,Complex.ofReal_re,Complex.ofReal_im,←mesh_quotient b a]
  refine ⟨div_le_div_of_nonneg_right ?_ (sq_nonneg _),rfl⟩
  exact (mul_le_mul_of_nonneg_right (fraction_mono le _) (by positivity : 0 ≤ 2/(4*C*C))).trans
    (last_relative hx P T _ good U (by positivity) f)

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.return_four
