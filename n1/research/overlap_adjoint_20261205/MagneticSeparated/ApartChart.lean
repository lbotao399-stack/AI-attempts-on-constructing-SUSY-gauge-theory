import ApartWords
import ApartSeven

/-!
# A four-site signal from the unchanged unmarked bound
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

variable [NeZero n] {U : Config n} {B D : ℝ} {s : Selection} {K : ℕ}
variable {d : Band U B} {T : BandSlope d} {Z : Reading d m}
variable {l : List (Fields n)} {a : State n} {b : ℝ} {j : ℕ}

variable (hd : 0 ≤ D) (h : loops (seam U) (D*(n:ℝ)⁻¹^2))
    (g : ready s B n K) (q : U ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4))
variable (o : Ordered Z) (p : PairedRead d.F u v) (len : m+4 = 6*n^4)
    (ne : Z.D.det ≠ 0)

open Filter Topology


def farFour (R : ℕ) (i l₁ j l₂ : RootColor n) :=
  ¬reaches ((R:ℝ)/n) i.1 l₁.1 ∧ ¬reaches ((R:ℝ)/n) j.1 l₂.1 ∧
  ¬reaches ((R:ℝ)/n) i.1 j.1 ∧ ¬reaches ((R:ℝ)/n) i.1 l₂.1 ∧
  ¬reaches ((R:ℝ)/n) l₁.1 j.1 ∧ ¬reaches ((R:ℝ)/n) l₁.1 l₂.1

def fourInside (R : ℕ) (δ : ℝ) (φ ψ : Site n → ℝ) (i l₁ j l₂ : RootColor n) :=
  δ ≤ φ i.1 ∧ δ ≤ φ l₁.1 ∧ δ ≤ ψ j.1 ∧ δ ≤ ψ l₂.1 ∧ farFour R i l₁ j l₂

include hd h g q o p len ne in
theorem twin_detect {R : ℕ} {C δ e : ℝ} (he : 0 ≤ e) (pos : 0 < δ)
    (cap : remainderBudget d D s localStencil ≤ C) (err : C*e ≤ δ)
    (fit : fitsSeven n R C δ)
    (φ ψ : Site n → ℝ) (hp : ∀ i, 0 ≤ φ i ∧ φ i ≤ 1) (hq : ∀ i, 0 ≤ ψ i ∧ ψ i ≤ 1)
    (far : ∀ i j, δ ≤ φ i → δ ≤ ψ j → ¬reaches ((R:ℝ)/n) i j)
    (high : 4*δ < (slotPair φ ψ (asSite u) (asSite (gridJ physicalJ u))
      (asSite v) (asSite (gridJ physicalJ v))).re)
    (x : State n) (cost : price Z u v (wordRadius d D s) (x-oriented Z u v) ≤ 2*e) :
    ∃ i l₁ j l₂ : RootColor n, fourInside R δ φ ψ i l₁ j l₂ ∧
      2*(⟪plusKet n,x⟫_ℂ).re < ‖twinRead i l₁ j l₂ x‖ := by
  obtain ⟨T⟩ := band_slope g d q
  have a : 0 < Z.D.det.re := by
    rw [reading_sign Z o,Complex.ofReal_re]
    exact norm_pos_iff.mpr ne
  have c : 0 ≤ C := le_trans (by unfold remainderBudget; positivity) cap
  have all (i j) : (pairRead i j (oriented Z u v)).re ≤ Z.D.det.re * ((n:ℝ)⁻¹^8 * C) :=
    (entry_ceiling hd h g q o p len ne i j).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left cap (by positivity)) a.le)
  obtain ⟨i,j,r,t,H⟩ := choose_seven φ ψ (fun i j => (pairRead i j (oriented Z u v)).re)
    pos a.le hp hq (leading_nn o p len ne) (leading_total o p len ne T)
    ((mul_lt_mul_of_pos_left high a).trans_eq (weighted_leading o p len ne T φ ψ).symm)
    c fit all 7 le_rfl
  obtain ⟨k,l,neq,mixed⟩ := twin_off o p len ne T i j (fun z => (H z).2.2)
  refine ⟨i k,i l,j k,j l,⟨(H k).1,(H l).1,(H k).2.1,(H l).2.1,
    r k l neq,t k l neq,far _ _ (H k).1 (H k).2.1,far _ _ (H k).1 (H l).2.1,
    far _ _ (H l).1 (H k).2.1,far _ _ (H l).1 (H l).2.1⟩,?_⟩
  have z := twin_paid hd h g q o p len ne he ((mul_le_mul_of_nonneg_right cap he).trans err)
    x cost (i k) (i l) (j k) (j l)
  linarith only [z,mixed]

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.twin_detect

/-!
# Four pairwise separated sites on the stable magnetic patch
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

def buffers (v₀ : Chosen p S σ.provider.ceiling σ.provider.a r J R e) (m d : ℕ)
    [NeZero m] : Prop :=
  interiorSafe m ((d:ℝ)/S.n) ∧ fitsSeven S.n d (remainderCap p.D v₀.terminal.B J p.s) (inside m)

def separateCells (i j : FlatSite m) :=
  tsupport (meshCell m (meshPoint i)) ×ˢ tsupport (meshCell m (meshPoint j)) ⊆ offPeriods

theorem separated_interiors [NeZero n] (away : separateCells i j) {ρ : ℝ}
    (safe : interiorSafe m ρ)
    (x y : Site n) (u : inside m ≤ sampleProfile i n x)
    (v : inside m ≤ sampleProfile j n y) : ¬reaches ρ x y := by
  intro w
  have f : sampleProfile i n y ≠ 0 := ((half_pos (inside_pos m)).trans_le (safe i n n x y u w)).ne'
  have g : sampleProfile j n y ≠ 0 := ((inside_pos m).trans_le v).ne'
  have l := away (a:=(unitSite y,unitSite y)) ⟨subset_tsupport _ f,subset_tsupport _ g⟩
  apply l
  refine ⟨0,?_⟩
  ext s
  simp

theorem unmarkedAt.separated {q : U ∈ patch (center v₀.terminal) ((S.n:ℝ)⁻¹^4)}
    {vac : State S.n} (g : StableMesh (σ:=σ) v₀ a i j) (b : 3 ≤ J)
    (away : separateCells i j) (wide : buffers (σ:=σ) v₀ m d)
    (c : unmarkedAt h side v₀ q vac) :
    ∃ k k' l l' : RootColor S.n,
      fourInside d (inside m) (sampleProfile i S.n) (sampleProfile j S.n) k k' l l' ∧
      2*(⟪plusKet S.n,vac⟫_ℂ).re < ‖twinRead k k' l l' vac‖ := by
  obtain ⟨k,l,T,⟨o⟩,u,y,pair,x,X,rfl,cost⟩ := c
  let rows := t.connected h.estimates side
  let F := v₀.band q k rows
  obtain ⟨_,size,_,inj,_⟩ := native_pair p.s v₀.terminal.timed F q
  rw [reading_size F T] at size
  have proj := (chosen_projection v₀ q k rows).1
  have s := (g.every t side h k U q).2 u y pair 0 (by rw [norm_zero]; positivity)
  rw [add_zero] at s
  have r : 4*inside m < (modeRead (meshBox a i) (meshBox a j) u y).re := by
    unfold inside
    linarith only [s]
  obtain ⟨k₀,k₁,l₀,l₁,chosen,scale⟩ := twin_detect p.p.le (p.loops _ U q)
    v₀.terminal.timed q o pair size (injective_det T inj) v₀.length.1 (inside_pos m)
    (remainder_cap F p.D p.s proj (local_mass.trans_le b)) g.remainder wide.2
    (sampleProfile i S.n) (sampleProfile j S.n) (fun x => mesh_unit a i (unitSite x))
    (fun x => mesh_unit a j (unitSite x)) (separated_interiors away wide.1) r X cost
  refine ⟨k₀,k₁,l₀,l₁,chosen,?_⟩
  simp only [twinRead,map_smul,inner_smul_right,Complex.re_ofReal_mul,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  rw [mul_left_comm (2:ℝ)]
  exact mul_lt_mul_of_pos_left scale (Real.exp_pos _)

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.separated_interiors
#print axioms XuGap.MagneticGrid.Centered.unmarkedAt.separated

/-!
# Both geometric conditions eventually hold on the original terminal scale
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

theorem seven_late (a : 2 < m) (A C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ x : ℝ in atTop, ∀ n d : ℕ, targetSide x ≤ n → (d:ℝ) ≤ A*(1+blockRadius x) →
      interiorSafe m ((d:ℝ)/n) ∧ fitsSeven n d C (inside m) := by
  have p := inside_pos m
  filter_upwards [mesh_buffer_late a A,side_late (216*(2*A+1)^4*C/inside m) 4,
    target_tendsto.eventually (eventually_ge_atTop 1)] with x g r u
  intro n d t q
  refine ⟨(g n t).mono (div_le_div_of_nonneg_right q (by positivity)),?_⟩
  have v := (r.le.trans t).trans (le_self_pow₀ (u.trans t) (by decide : (4:ℕ) ≠ 0))
  rw [div_mul_eq_mul_div,div_le_iff₀ p] at v
  have z : 2*(d:ℝ)+1 ≤ (2*A+1)*(1+blockRadius x) := by
    linarith only [q,Nat.cast_nonneg (α:=ℝ) (blockRadius x)]
  unfold fitsSeven
  refine le_trans ?_ v
  rw [show 216*(2*A+1)^4*C*(1+(blockRadius x:ℝ))^4 =
      216*((2*A+1)*(1+blockRadius x))^4*C by ring]
  gcongr

theorem buffers_late (a : 2 < m) (p : PatchChoice) (σ : HistoryScale) (A J : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ S : MagneticScales, targetSide x ≤ S.n →
    ∀ r R e, ∀ v : Chosen p S σ.provider.ceiling σ.provider.a r J R e,
    ∀ d : ℕ, (d:ℝ) ≤ A*(1+blockRadius x) → buffers (σ:=σ) v m d := by
  filter_upwards [seven_late a A
    (remainderCap p.D (totalPrice p.D (connectedPrice p.s σ.provider.ceiling σ.provider.a)) J p.s)
    (cap_nonneg _ _ _ _)] with x h
  exact fun S t _ _ _ v d b => h S.n d t b

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.seven_late
#print axioms XuGap.MagneticGrid.Centered.buffers_late
