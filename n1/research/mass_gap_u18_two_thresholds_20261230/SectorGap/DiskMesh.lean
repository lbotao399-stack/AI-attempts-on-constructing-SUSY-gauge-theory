import SectorGap.DiskCosts

/-!
# Stability under inexact measurements on a fixed mesh

Only the exact functions are required to be holomorphic. Approximations
can jump when a truncation order changes. Their chord errors are at most
twice the mesh width, without dividing by either partition function.
-/

noncomputable section
open Filter Set Topology LatticeGap LatticeDag.Energy
namespace SectorGap.FromMoments
open EnergyGrid

variable {f g : ℕ → ℕ → ℝ} {l r x : ℝ} {c k : ℕ → ℕ}

theorem compare_limits (h : ∀ c k : ℕ → ℕ, StrictMono c → (∀ j, k j ≤ c j) →
    ∃ d : ℕ → ℕ, StrictMono d ∧ ∃ u,
      Tendsto (fun j => f (c (d j)) (k (d j))) atTop (𝓝 u) ∧
      Tendsto (fun j => g (c (d j)) (k (d j))) atTop (𝓝 u)) :
    VanishesAbove f ↔ VanishesAbove g := by
  constructor
  · intro w
    apply from_cells
    intro c k hc hk
    obtain ⟨d,hd,u,a,b⟩ := h c k hc hk
    exact ⟨d,hd,u,w.limit (k := k ∘ d) (hc.comp hd) (fun j => hk (d j)) a,b⟩
  · intro w
    apply from_cells
    intro c k hc hk
    obtain ⟨d,hd,u,a,b⟩ := h c k hc hk
    exact ⟨d,hd,u,w.limit (k := k ∘ d) (hc.comp hd) (fun j => hk (d j)) b,a⟩

theorem nearby {p q ε : ℕ → ℝ} (tp : Tendsto p atTop (𝓝 x))
    (te : Tendsto ε atTop (𝓝 0)) (e : ∀ j, |p j - q j| ≤ ε j) :
    Tendsto q atTop (𝓝 x) := by
  have below : Tendsto (fun j => p j - ε j) atTop (𝓝 x) := by simpa using tp.sub te
  have above : Tendsto (fun j => p j + ε j) atTop (𝓝 x) := by simpa using tp.add te
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le below above
    (fun j => by linarith [(abs_le.mp (e j)).2]) (fun j => by linarith [(abs_le.mp (e j)).1])

theorem difference {F G : ℂ → ℂ} (h : l < r) (N k : ℕ)
    (e : ∀ z : ℂ, ‖F z - G z‖ ≤ width l r N ^ 2) :
    |chord F (node l r N k) (node l r N (k+1)) -
      chord G (node l r N k) (node l r N (k+1))| ≤ 2 * width l r N := by
  have p := width_pos h N
  have b (z : ℂ) : |(F z).re - (G z).re| ≤ width l r N ^ 2 := by
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (e z)
  rw [next_node,chord,chord,add_sub_cancel_left,← sub_div,abs_div,abs_of_pos p,div_le_iff₀ p]
  have a := abs_le.mp (b (node l r N k))
  have y := abs_le.mp (b ((node l r N k + width l r N : ℝ) : ℂ))
  rw [abs_le]
  constructor <;> linarith [a.1,a.2,y.1,y.2]

theorem transfer {F G : ℕ → ℂ → ℂ} {A B : ℝ} (h : l < r) (hc : StrictMono c)
    (e : ∀ N z, ‖F N z - G N z‖ ≤ width l r N ^ 2)
    (ta : Tendsto (fun j => (F (c j) (node l r (c j) (k j))).re) atTop (𝓝 A))
    (tb : Tendsto (fun j => chord (F (c j)) (node l r (c j) (k j))
      (node l r (c j) (k j+1))) atTop (𝓝 B)) :
    Tendsto (fun j => (G (c j) (node l r (c j) (k j))).re) atTop (𝓝 A) ∧
    Tendsto (fun j => chord (G (c j)) (node l r (c j) (k j))
      (node l r (c j) (k j+1))) atTop (𝓝 B) := by
  have t := (width_zero l r).comp hc.tendsto_atTop
  have u : Tendsto (fun j => width l r (c j) ^ 2) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,zero_pow (by decide : (2:ℕ) ≠ 0)] using t.pow 2
  have v : Tendsto (fun j => 2 * width l r (c j)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero] using t.const_mul 2
  refine ⟨nearby ta u (fun j => ?_), nearby tb v fun j => difference h (c j) (k j) (e _)⟩
  rw [← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans (e _ _)

structure Reads (s : ℕ → Reading) (q : Reading) : Prop where
  x : Tendsto (fun j => (s j).x) atTop (𝓝 q.x)
  a : Tendsto (fun j => (s j).a) atTop (𝓝 q.a)
  p : Tendsto (fun j => (s j).p) atTop (𝓝 q.p)
  z : Tendsto (fun j => (s j).z) atTop (𝓝 q.z)

variable {fam : CouplingFamily} (u : PhysicalSector.Bare fam)

def cellA (i N : ℕ) (z : ℂ) := approxA u i N z (width fam.lo fam.hi N ^ 2)
def cellP (i N : ℕ) (z : ℂ) := approxP u i N z (width fam.lo fam.hi N ^ 2)

def readCell (i N k : ℕ) : Reading :=
  let x := node fam.lo fam.hi N k
  let y := node fam.lo fam.hi N (k+1)
  ⟨x,(cellA u i N x).re,(cellP u i N x).re,
    cross (vol fam i) (cellA u i N x).re (cellP u i N x).re
      (chord (cellA u i N) x y) (chord (cellP u i N) x y) (chord (u.b i N) x y)⟩

theorem read {i : ℕ} {D P b : ℂ → ℂ} (q : Normal u.disk i c D P b)
    (size : PartitionSize u.disk) (rate : CouplingRate u.disk) (hc : StrictMono c)
    (hk : ∀ j, k j ≤ c j) (hx : x ∈ fam.I)
    (ht : Tendsto (fun j => node fam.lo fam.hi (c j) (k j)) atTop (𝓝 x)) :
    Reads (fun j => readCell u i (c j) (k j))
      ⟨x,(D x).re,(P x).re,pointCross u.disk i x D P b⟩ := by
  obtain ⟨_,h⟩ := size
  obtain ⟨hb,tb⟩ := q.chords_b rate hc hk hx ht
  have ht' : Tendsto (fun j => node fam.lo fam.hi (c j) (k j+1)) atTop (𝓝 x) := by
    simp only [next_node]
    simpa only [add_zero] using ht.add ((width_zero fam.lo fam.hi).comp hc.tendsto_atTop)
  have ca := chords (fun _ hy => inside u.disk hy) (fun j => (h i (c j)).1)
    (q.ta.deriv (.of_forall fun j => (h i (c j)).1) Metric.isOpen_ball)
    (q.da.deriv Metric.isOpen_ball) hx (fun j => cell fam.lt (hk j)) ht ht'
  have cp := chords (fun _ hy => inside u.disk hy) (fun j => (h i (c j)).2.1)
    (q.tp.deriv (.of_forall fun j => (h i (c j)).2.1) Metric.isOpen_ball)
    (q.dp.deriv Metric.isOpen_ball) hx (fun j => cell fam.lt (hk j)) ht ht'
  obtain ⟨ta,da⟩ := transfer (k := k) (F := u.disk.F i) (G := cellA u i) fam.lt hc
    (fun N z => certifiedA u i N z (pow_pos (width_pos fam.lt N) 2))
    (moving q.ta q.da (inside u.disk hx) ht) ca
  obtain ⟨tp,dp⟩ := transfer (k := k) (F := u.disk.FP i) (G := cellP u i) fam.lt hc
    (fun N z => certifiedP u i N z (pow_pos (width_pos fam.lt N) 2))
    (moving q.tp q.dp (inside u.disk hx) ht) cp
  exact ⟨ht,ta,tp,cross_limit ta tp da dp tb hb⟩

theorem statistic (size : PartitionSize u.disk) (rate : CouplingRate u.disk)
    (i : ℕ) (γ : Reading → ℝ)
    (continuous : ∀ s t, Reads s t → Tendsto (fun j => γ (s j)) atTop (𝓝 (γ t))) :
    VanishesAbove (fun N k => γ (readCell u i N k)) ↔
    VanishesAbove (fun N k => γ (sample u.disk i N k)) := by
  apply compare_limits
  intro c k hc hk
  obtain ⟨x,hx,p,hp,t⟩ := select fam.lt hk
  obtain ⟨d,hd,D,P,b,q⟩ := extract size rate i (c ∘ p)
  have m : ∀ j, (k ∘ p ∘ d) j ≤ ((c ∘ p) ∘ d) j := fun j => hk _
  have h := (hc.comp hp).comp hd
  have u₁ := read u q size rate h m hx (t.comp hd.tendsto_atTop)
  have u₂ := (q.read size rate h m hx (t.comp hd.tendsto_atTop)).2
  refine ⟨p ∘ d,hp.comp hd,γ ⟨x,(D x).re,(P x).re,pointCross u.disk i x D P b⟩,
    continuous _ _ u₁,?_⟩
  exact continuous (fun j => sample u.disk i (c (p (d j))) (k (p (d j)))) _
    ⟨u₂.node,u₂.a,u₂.p,u₂.z⟩

end SectorGap.FromMoments

#print axioms SectorGap.FromMoments.compare_limits
#print axioms SectorGap.FromMoments.nearby
#print axioms SectorGap.FromMoments.difference
#print axioms SectorGap.FromMoments.transfer
#print axioms SectorGap.FromMoments.read
#print axioms SectorGap.FromMoments.statistic
