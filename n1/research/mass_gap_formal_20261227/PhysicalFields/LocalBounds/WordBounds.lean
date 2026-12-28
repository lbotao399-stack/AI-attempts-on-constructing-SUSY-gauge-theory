import LocalBounds.TimeSites
import LocalBounds.UniformProducts

/-!
The compact equal-time result of C2 applies to every physical band,
not just the first one. Two arbitrary labels are allowed, with no
parity restriction on either factor, and no intermediate energy cut.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose
open Continuum
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 155000
set_option maxRecDepth 4500

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    {g : Generators m} {S Λ : Type*} [AddCommGroup S] [Module ℝ S] {t : Tests S}
    {F : PointFamily m Λ} {w : Momentum} {r : ℝ}
    {n : ℕ} {M : ℝ} {W : ℕ → Ops D}
local notation "OpH" => H →L[ℂ] H


theorem Compose.read_band (s : Sector D) (he : 0 < e) (A : Ops D) (u : H) :
    cutAt s e A u =
      s.P e (s.pieces.read (⌊e⌋₊+1) (A.act (s.cut.core he.le u))) := by
  have h : e ≤ ((⌊e⌋₊ + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one e).le
  rw [cutAt,dif_pos he,s.pieces_read,Sector.lower,if_neg (Nat.succ_ne_zero _),
    s.reverse_nest he.le h]
  rfl

def Compose.wholeBounds (s : Sector D) (W : ℕ → Ops D) (M : ℝ) (n : ℕ) : Prop :=
  0 ≤ M ∧ ∀ e : ℝ, 0 < e → CauchySeq (fun j => cutAt s e (W j)) ∧
    ∀ j, ‖cutAt s e (W j)‖ ≤ M * (1+e)^n

theorem Compose.all_words {ι K : Type*} {C : ℝ} {b : ContDiffBump (0:ℝ)}
    (G : K → SeparatedFields ι s.pieces n C b) (hc : 0 ≤ C)
    (l : List ι) (hl : l.Nodup) (c : ι → ContDiffBump (0:ℝ))
    (R : K → ℕ → SeparatedFields ι s.pieces n C b)
    (avg : ∀ k j i, TimeAverageOf ((R k j).field i) ((G k).field i)
      (timeDilate (timeBump (c i)) (2^j)))
    (U : K → ℕ → Ops D)
    (value : ∀ k j, (U k j).act = (G k).smoothWord
      (fun i => timeDilate (timeBump (c i)) (2^j)) l) :
    ∃ (d : ℕ) (M : ℝ), ∀ k, wholeBounds s (U k) M d := by
  obtain ⟨d,M,hM,h⟩ := uniform_products (E := fun _ : K => s.pieces) G hc l hl c R avg
  refine ⟨d,M,fun k => ⟨hM,?_⟩⟩
  intro e he
  have h' : e ≤ ((⌊e⌋₊ + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one e).le
  obtain ⟨⟨V,_,ht⟩,hb⟩ := h k e he.le (s.input he.le (Nat.succ_pos _) h')
    (s.P e) (s.cut.contract e he.le) (fun j => cutAt s e (U k j))
    (fun j u => by rw [read_band s he,value];rfl)
  exact ⟨ht.cauchySeq,hb⟩

def Compose.orderedWord (g : Generators m) (pos : ∀ u : D, 0 ≤ (⟪u,s.energy u⟫_ℂ).re)
    (F : PointFamily m Λ) (a b : Λ) (w : Momentum) (r : ℝ) (j : ℕ) : Ops D :=
  siteRead g pos (F.point a) j (sitePosition w r false) *
    siteRead g pos (F.point b) j (sitePosition w r true)

theorem Compose.ordered_bounds (g : Generators m) (pos : ∀ u : D, 0 ≤ (⟪u,s.energy u⟫_ℂ).re)
    (loc : F.Local g pos t) (hw : w 0 = 0) (hu : ‖w‖ = 1) (a b : Λ) :
    ∃ (d : ℕ) (M : ℝ), ∀ r : ℝ, 1 ≤ r → wholeBounds s (orderedWord g pos F a b w r) M d := by
  let ℓ : Fin 4 → Λ := ![b,a,b,a]
  let U (k : Spread) (j : ℕ) := orderedWord g pos F (ℓ (siteTag k.1 false))
    (ℓ (siteTag k.1 true)) w k.2 j
  obtain ⟨d,M,h⟩ := all_words (timeFamily g pos F loc ℓ hw hu)
    ((Chart.cost_nonneg _).trans (site_cost F ℓ 0)) [false,true] (by decide)
    (fun _ => innerTime) (averagedFamily g pos F loc ℓ hw hu)
    (family_average g pos F loc ℓ hw hu) U (by
      intro k j
      simp only [SeparatedFields.smoothWord,List.map_cons,List.map_nil,
        List.prod_cons,List.prod_nil,mul_one]
      rfl)
  exact ⟨d,M,fun r hr => h (0,⟨r,hr⟩)⟩

#print axioms XuGap.Compose.read_band
#print axioms XuGap.Compose.all_words
#print axioms XuGap.Compose.ordered_bounds
end XuGap
