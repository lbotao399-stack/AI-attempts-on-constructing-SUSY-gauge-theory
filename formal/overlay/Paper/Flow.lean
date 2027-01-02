import YM.SU5.FiniteGaugeData.LocalLimit.Voyage
import ExactRunning.Final.Gold

/-! # The flow of the coupling: definitions and existence -/
noncomputable section
set_option maxRecDepth 3000
namespace Paper
open YM YM.CF YM.CF.Py YM.CF.Py.Rate YM.CF.Py.Rate.LocalLimit YM.CF.Vale YM.CF.Scree YM.CF.Skye YM.CF.Fock YM.CF.Cloak YM.Tree Filter Finset
open YM.Push.SectorMeasure (Chi)
open YM.Pressure (temp)
open scoped Topology

/-- The choices that are made once, before the coupling, the period and the cutoff: the odd block ratio `R.L`, the averaging rule of the gauge field
`K.bind`, the form of the bare plaquette action, and the functions that bound the errors. The number `x` is the prescribed inverse
coupling `4/g²` at the last scale. -/
abbrev Setting := Preparation

namespace Setting
variable (P : Setting)
/-- The same choices with another prescribed inverse coupling. -/
def withCoupling (x : ℝ) (h : P.genesis ≤ x) : Setting := {P with x := x, early := h}
/-- The ratio `b` of the block steps. -/
def ratio : ℕ := P.R.L.val
/-- The expected inverse coupling `4/g²` at scale `j` from the gauge field alone. Scale `0` is the last and coarsest one. -/
def expected (j : ℕ) : ℝ := hat P.R.L P.x j
/-- The bound of the interaction at scale `j`: `β^(-1/2) * t`, where `β` is the expected inverse coupling at scale `j+1` and `t` the largest distance of a plaquette from
one in the region of small fields at scale `j`. -/
def smallness (j : ℕ) : ℝ := dleaf P.R.L (P.expected j)
end Setting

/-- A gauge field for `n` gluino sites in each direction: an element of `SU(2)` for each link of the periodic lattice with `2n` sites. -/
abbrev GaugeConfig (n : ℕ+) := Pane n

open Classical in
/-- The density of the bare lattice theory with `4/g² = β`. It is zero unless every plaquette is within `t` of one. There it is the exponential of the plaquette
action times the vector of the gluino. The occupied subspace at `babyM` is the positive spectral subspace
of the Hermitian Wilson operator. See `Paper.Occupied.positive_modes` and `Paper.Occupied.bare_projection`. -/
def bareDensity (P : Setting) {n : ℕ+} (β t : ℝ) (V : GaugeConfig (Scree.mid n P.block)) : Phys (Scree.mid n P.block) :=
  if ∀ p, SU.group.chord (Lattice.faceValue V p) ≤ t then
    Complex.exp (-((β*basicP P.K.top.clip V : ℝ) : ℂ)) • Spire.changeM P.U V babyM else 0

/-- The lattices of `k` block steps. Scale `k` is the finest one, scale `0` the last. The side of the lattice is proportional to `m`. -/
structure Ladder (P : Setting) (m : ℕ+) (k : ℕ) where
  /-- The size of the region of small fields at each scale. -/
  month : Month P.x 1 6 2 P.N0 P.V P.W
  /-- The lattice is large enough for the bounds. -/
  fits : month.q ≤ m.val ∧ 61 ≤ m.val
  /-- The coupling is small enough for the bounds. -/
  late : P.delay ≤ P.x ∧ 1 ≤ P.x
  /-- A smooth gauge field for each gauge field, equal to it away from large plaquettes. The gluino operator is defined with it. -/
  loom : Cape m P.block P.R.L
  smooth : CanCape P.J Chi.canonical m loom
  /-- The small fields are among those for which `loom` does not change the field, and it has probability zero that the distance of a plaquette from one is
  equal to the bound that defines them. -/
  regular : ∀ j, (month.a j).threshold ≤ P.J.k ∧ Rue.IsleB SU.group (month.a j).threshold
  /-- The momenta at which the coupling and the kinetic term of the gluino are read off. -/
  freq : ℕ → ℝ
  freqs : ∀ j, Frequency P.R.L (cell m P.block P.R.L j) (freq j)

/-- The parameters of an effective density: the inverse coupling `4/g²`, the interaction (one term for each region), the activities of the
regions with large fields, and a constant. -/
structure Couplings (n : ℕ+) where
  beta : ℝ
  interaction : RegBudget n
  large : ForceBudget n
  constant : ℂ

namespace Ladder
variable {P : Setting} {m : ℕ+} {k : ℕ} (H : Ladder P m k)
/-- The number of gluino sites in each direction at scale `j`. -/
abbrev side (_ : Ladder P m k) (j : ℕ) : ℕ+ := cell m P.block P.R.L j
/-- The largest distance of a plaquette from one for small fields. -/
def radius (j : ℕ) : ℝ := (H.month.a j).threshold
/-- The gluino determinants of all steps: the quadratic part of the gluino action at each scale, and the changes of the coupling. -/
def gluino : P.V.L.Last P.U P.W.C m k := P.W.arm (H.month.large.trans H.fits.1) k
/-- The effective action at scale `j`: the gauge action of `k-j` steps with the given coupling, the quadratic action of the gluino, the interaction, the
large fields and the constant. -/
def action (j : ℕ) (c : Couplings (H.side j)) : GramM (H.side j) :=
  ⟨H.month.a j,P.V.L.path (k-j),P.K.top.clip,c.beta,H.gluino.Q j,c.interaction,0,c.large,c.constant⟩
/-- The density of the gauge field. Its values are vectors in the Fock space of the gluino modes. The gauge field lives on the lattice
with twice as many sites in each direction. The second argument consists of independent random labels of the sites, which occur in the choice of `loom`. -/
def density (j : ℕ) (c : Couplings (H.side j)) : Orbit (H.side j) → Phys (H.side j) := denZ (H.action j c) P.U (H.loom j)
/-- The partition function: the integral of the component of the density along the vector of the free gluino. -/
def partition (j : ℕ) (c : Couplings (H.side j)) : ℂ := partitionZ (H.action j c) P.U (H.loom j)
/-- One block step: a density at scale `j+1` gives a density at scale `j`. The fine field `W` is integrated against the probability density of the block field `V`,
which is concentrated near the averages of `W` with a width given by the inverse coupling `β`. The gluino is averaged after a gauge transformation of `W` to the gauge of
a forest, and the result is the mean over all forests. The factor `w` changes the normalization of the gluino. -/
def blockStep (j : ℕ) (β : ℝ) (w : Haro.SpaceM) (ρ : Orbit (H.side (j+1)) → Phys (H.side (j+1))) (V : Orbit (H.side j)) : Phys (H.side j) :=
  let G := apt m P.block P.R.L j
  let T := P.V.L.op (k-1-j) (kint m P.block P.R.L j)
  ∫ W, (Fintype.card (Forest (Rush.ratio G)) : ℝ)⁻¹ • ∑ F : Forest (Rush.ratio G),
    T.density β W.1 V.1 • scaleZ w.val
      (Dial.fire (Vault.Thread P.K.j) G (H.gluino.Q (j+1)).M (Peaks.unionP (Skye.seine G F Chi.canonical P.J.d (H.loom (j+1) W) (H.loom j V),H.loom j V))
        (cartsL (Peaks.switchG G).symm (ρ W))) ∂city (H.side (j+1))
/-- The interaction and the activities of the large fields at scale `j` have norm at most `δ`. The norm of a term contains an exponential weight for the size
of the region and a factor for each derivative and each gluino field. The terms respect gauge invariance and the
lattice symmetries, and each changes the number of occupied gluino modes by a multiple of four. The part of the interaction that would change the coupling or the kinetic term of the gluino is zero. -/
def IsSmall (j : ℕ) (δ : ℝ) (c : Couplings (H.side j)) : Prop :=
  Charged (s:=H.side j) (H.month.a j) (H.gluino.Q j) P.K.j P.R.L.val P.h δ (c.interaction,c.large)
/-- The interactions and the activities of the large fields of two sets of parameters differ by at most `δ` in the norm of `IsSmall`. -/
def Close (j : ℕ) (δ : ℝ) (c c' : Couplings (H.side j)) : Prop :=
  Cost (s:=H.side j) (H.month.a j) P.h δ ((c.interaction,c.large)-(c'.interaction,c'.large))
/-- The change of `4/g²` in the step from scale `j+1` to scale `j` that the quadratic fluctuations give: a part from the gauge field and a part from the gluino. -/
def oneLoop (j : ℕ) : ℝ := P.V.L.charge (k-1-j)+H.gluino.shift j
end Ladder

/-- A sequence of `k` block steps that starts from the bare lattice theory. -/
structure History (P : Setting) (m : ℕ+) (k : ℕ) extends Ladder P m k where
  /-- Lower bounds of the constants that the steps divide out. -/
  weight : ℕ → ℝ
  /-- The effective actions at all scales, with the properties below. -/
  steps : Parcel P.J Chi.canonical P.h P.δ P.C P.R0 month fits.1 loom weight freq k

namespace History
variable {P : Setting} {m : ℕ+} {k : ℕ} (H : History P m k)
/-- The parameters of the effective density at scale `j`. -/
def couplings (j : ℕ) : Couplings (H.side j) :=
  ⟨(H.steps.gram j).beta,(H.steps.gram j).F,(H.steps.gram j).K,(H.steps.gram j).v⟩
/-- The inverse coupling `1/g²` at scale `j`. -/
def inverseCoupling (j : ℕ) : ℝ := (H.couplings j).beta/4
/-- The effective density at scale `j`. -/
def effective (j : ℕ) : Orbit (H.side j) → Phys (H.side j) := H.density j (H.couplings j)
end History

lemma tone_countable (L : ℕ+) : ∃ E : ℝ, {x : ℝ | E ≤ x ∧ ¬ Toned L x}.Countable := by
  obtain ⟨z,h⟩ := Rue.arrests
  have hp (i : ℕ) : Set.Countable {x:ℝ| z<x ∧ ¬ Rue.IsleB SU.group (temp (hat L x i))} := by
    apply Set.countable_of_injective_of_countable_image (f:=fun x => temp (hat L x i))
    · intro x hx y hy p
      have := h.injOn (lt_of_lt_of_le (show z<x from hx.1) (Vale.crown ..)) (lt_of_lt_of_le (show z<y from hy.1) (Vale.crown ..)) p
      exact add_right_cancel this
    refine (Rue.island SU.group).mono ?_
    rintro x ⟨y,t,e⟩
    subst x
    exact t.2
  refine ⟨z+1,(Set.countable_iUnion hp).mono ?_⟩
  rintro x ⟨h1,h2⟩
  obtain ⟨i,hi⟩ := not_forall.mp h2
  exact Set.mem_iUnion.mpr ⟨i,by linarith,hi⟩

theorem history_exists (P : Setting) : ∃ (x₀ : ℝ) (E : Set ℝ), E.Countable ∧ P.genesis ≤ x₀ ∧ ∀ x (h : P.genesis ≤ x), x₀ ≤ x → x ∉ E →
    ∃ m₀ : ℕ, ∀ M : ℕ+, m₀ ≤ M → ∀ k, Nonempty (History (P.withCoupling x h) (M*P.M) k) := by
  obtain ⟨E,hE⟩ := tone_countable P.R.L
  obtain ⟨z,M₁,hz,hm⟩ := grant_music P.V P.W
  have hu := usable P.V P.W P.J (N0:=P.N0) (D:=P.δ) (d0:=P.delay) P.app.post P.app.earns @hm
  obtain ⟨y,hy⟩ := eventually_atTop.mp hu
  refine ⟨max (max y E) P.genesis,_,hE,le_max_right _ _,fun x h hx hn => ?_⟩
  have t : Toned P.R.L x := by
    by_contra t
    exact hn ⟨((le_max_right _ _).trans (le_max_left _ _)).trans hx,t⟩
  obtain ⟨T,w⟩ := hy x (((le_max_left _ _).trans (le_max_left _ _)).trans hx) t
  refine ⟨T.q+P.J.h+61,fun M hM k => ?_⟩
  have pM : 0<P.M.val := P.M.property
  have big : M.val ≤ (M*P.M).val := Nat.le_mul_of_pos_right _ pM
  have hM' : T.q+P.J.h+61 ≤ M.val := hM
  have ht : T.q ≤ (M*P.M).val := by omega
  have hl : 61 ≤ (M*P.M).val := by omega
  obtain ⟨S,hS⟩ := cape_exists (V:=P.V) (W:=P.W) (J:=P.J) (q:=Chi.canonical) (B:=P.block) (m:=M) (by omega)
  have small := w.native (M*P.M) ht
  have freq (i : ℕ) : Frequency P.R.L (cell (M*P.M) P.block P.R.L i) (commonQ P.R P.block (M*P.M) i) := by
    have hf := commonFreq (R:=P.R) (B:=P.block) (m:=M*P.M) (k:=0) (n:=i) (n':=i) small le_rfl
    have e : rung P.R (M*P.M) 0 = M*P.M := by
      apply Subtype.ext
      change (M*P.M).val*(P.R.L^0).val=_
      simp only [PNat.pow_coe, pow_zero]
      exact Nat.mul_one _
    rwa [e] at hf
  have bon := actual_can (h:=P.h) (ht:=ht) w hS hl freq k
  obtain ⟨b,hb⟩ := Branch.existsSolve P.H bon (z:=0) (by
    rw [abs_zero]
    exact Branch.Rx_pos (w.walk.prices _ le_rfl).grade)
  obtain ⟨X,-⟩ := Parcel.send ht bon P.H hb
  exact ⟨⟨⟨T,⟨ht,hl⟩,⟨w.walk.late,(w.walk.prices _ le_rfl).grade⟩,S,hS,fun j => ⟨w.walk.pole j,w.walk.isle j⟩,_,freq⟩,_,X⟩⟩
end Paper
