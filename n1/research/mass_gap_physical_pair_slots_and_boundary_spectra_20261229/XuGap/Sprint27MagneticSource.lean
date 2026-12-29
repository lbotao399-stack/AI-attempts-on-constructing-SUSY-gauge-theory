import XuGap.Sprint27HeldChain

/-!
# The magnetic occupation prescription, with the literal marked and vacuum kets

The four ordered creator slots below are those of BareMass.double_mass
after both signs have been accounted for. These are source coordinates
for the ordered occupation calculation. The fine periodic-spin Berezin
comparison is a separate question.
-/
noncomputable section
namespace XuGap.Sprint27
open scoped InnerProductSpace
open MeasureTheory ExteriorAlgebra
open XuGap.MagneticGrid
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Config slotCount slotOrder linkMeasure)

variable {n k : ℕ}

/-- The centered X column in plus/minus spin order, applied from the left. -/
def xLetter (x : Slot n) (v : State n) : State n :=
  if h : x.2.1.val < 2 then plusX (x.1,x.2.2) ⟨x.2.1.val,h⟩ v
  else eraseField (fieldUnit (x.1,x.2.2) x.2.1) v

def phiRead (v : State n) (l : List (Fin (slotCount n))) : ℂ :=
  ⟪plusKet n, l.foldr (fun i t => xLetter ((slotOrder n).symm i) t) v⟫_ℂ

def phi (v : State n) : Grass (Fine n) := assemble (phiRead v)

theorem phi_coeff (v : State n) (s : Finset (Fin (slotCount n))) :
    coeff (labels s) (phi v) = phiRead v (s.sort (· ≤ ·)) :=
  coeff_assemble _ _

theorem phi_empty (v : State n) : coeff [] (phi v) = ⟪plusKet n,v⟫_ℂ :=
  empty_assemble (phiRead v)

/-- At fixed roots label the actual four ordered creation columns. -/
def markedState (i j : RootColor n) (v : State n) (l : List (Fin 4)) : State n :=
  l.foldr (fun b t => insertField
    (![fieldUnit i 0,fieldUnit i 1,fieldUnit j 0,fieldUnit j 1] b) t) v

theorem marked_full (i j : RootColor n) (v : State n) :
    markedState i j v (List.finRange 4) = singleMass i (singleMass j v) := by
  rw [double_mass]
  rfl

def markedTable (v : State n) (f g : Site n → ℝ) (c : ℝ) (l : List (Fin 4)) : Grass (Fine n) :=
  (c:ℂ)^2 • ∑ i : RootColor n, ∑ j : RootColor n,
    ((f i.1:ℂ) * (g j.1:ℂ)) • phi (markedState i j v l)

theorem marked_empty (v : State n) (f g : Site n → ℝ) (c : ℝ) :
    coeff [] (markedTable v f g c (List.finRange 4)) = barePair (plusKet n) v f g c := by
  rw [markedTable, coeff_smul, ← reader_eq]
  simp only [map_sum, map_smul, reader_eq, phi_empty, marked_full, smul_eq_mul, barePair]

/-- Restore the ordinary residual contact before applying the reset.
Only the residual slots receive it. -/
def pack (F : List (Fin k) → Grass (Fine n)) : Grass (Tags k × Fine n) :=
  map (LinearMap.inr ℂ (Tags k) (Fine n)) (contact (microContact n)) * table F

theorem pack_reset {W : Type} [AddCommGroup W] [Module ℂ W]
    (F : List (Fin k) → Grass (Fine n)) (s : Finset (Fin k)) (B : Fine n →ₗ[ℂ] W) :
    extract (labels s) (reset (microContact n) B (pack F)) =
      map B (F (s.sort (· ≤ ·))) := by
  rw [pack, reset_once, labels, extract_table]

theorem pack_projection (F : List (Fin k) → Grass (Fine n)) :
    coeff (labels Finset.univ) (map (fstTag (Tags k) (Fine n)) (pack F)) =
      coeff [] (F (List.finRange k)) := by
  rw [← empty_return _ (microContact n) (LinearMap.id : Fine n →ₗ[ℂ] Fine n), pack_reset,
    Fin.sort_univ, coeff_map, List.map_nil]

variable {S : MagneticScales} {b : Micro S} {z : Chain b.side S.n}
  {W α : Type} [AddCommGroup W] [Module ℂ W] [MeasurableSpace α]
local instance (b : Micro S) : NeZero b.side := ⟨(micro_side b).ne'⟩

def magneticHeld (b : Micro S) {z : Chain b.side S.n} (aux : Aux z α (Fine b.side) W)
    (F : Config b.side → List (Fin k) → Grass (Fine b.side)) (Y : Config S.n) : ℝ :=
  Real.exp (-b.u) * (held aux (fun U => (twistedGauge b.β U : ℂ)) (labels Finset.univ)
    (microContact b.side) (fun U => pack (F U)) [] Y).re

theorem magnetic_read (aux : Aux z α (Fine b.side) W)
    (F : Config b.side → List (Fin k) → Grass (Fine b.side)) (Y : Config S.n) :
    magneticHeld b aux F Y = Real.exp (-b.u) * z.out
      (fun U => twistedGauge b.β U * (coeff [] (F U (List.finRange k))).re) Y := by
  rw [magneticHeld, held_empty, complexOut_re]
  simp only [fineRead, pack_projection, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

def vacTable (b : Micro S) (U : Config b.side) (_ : List (Fin 0)) := phi (fineKet U)

def pairTable (b : Micro S) (K : ℕ) (U : Config b.side) :=
  markedTable (fineKet U) (gridProbe b.side 0 K) (gridProbe b.side Real.pi K) b.mass

theorem vac_held (aux : Aux z α (Fine b.side) W) :
    magneticHeld b aux (vacTable b) = atTerminal z b.vac := by
  funext Y
  rw [magnetic_read]
  simp only [vacTable, phi_empty]
  rfl

theorem pair_held (aux : Aux z α (Fine b.side) W) (K : ℕ) :
    magneticHeld b aux (pairTable b K) = atTerminal z (b.pair K) := by
  funext Y
  rw [magnetic_read]
  simp only [pairTable, marked_empty]
  rfl

/-- One auxiliary chain, one label law and one history column, with the
same compensation in the two integrals. No division occurs. -/
theorem common_return (aux : Aux z α (Fine b.side) W) (K : ℕ) :
    Integrable (magneticHeld b aux (vacTable b)) (linkMeasure S.n) ∧
    Integrable (magneticHeld b aux (pairTable b K)) (linkMeasure S.n) ∧
    (∫ Y, magneticHeld b aux (vacTable b) Y ∂linkMeasure S.n) = b.vac.compensated ∧
    (∫ Y, magneticHeld b aux (pairTable b K) Y ∂linkMeasure S.n) = (b.pair K).compensated := by
  rw [vac_held, pair_held]
  exact ⟨terminal_integrable z _, terminal_integrable z _, terminal_original z _,
    terminal_original z _⟩

end XuGap.Sprint27
end

#print axioms XuGap.Sprint27.phi_coeff
#print axioms XuGap.Sprint27.phi_empty
#print axioms XuGap.Sprint27.marked_full
#print axioms XuGap.Sprint27.marked_empty
#print axioms XuGap.Sprint27.pack_reset
#print axioms XuGap.Sprint27.pack_projection
#print axioms XuGap.Sprint27.magnetic_read
#print axioms XuGap.Sprint27.vac_held
#print axioms XuGap.Sprint27.pair_held
#print axioms XuGap.Sprint27.common_return
