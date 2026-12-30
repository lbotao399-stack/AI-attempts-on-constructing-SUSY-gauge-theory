import Std

/-!
Finite identities for the occupied rectangular substitution.

F and G denote the full fine and coarse spaces. U is the augmented
target F₊ ⊕ G₋. Use Q = 1−H for the complement of the coarse band.
All maps act on vectors in the indicated order. The proof only uses
addition of vectors. The choice of the adjoint maps, the two Gram
bounds, and estimates on spatial kernels belong to the source bridge.
-/
namespace Rectangular

class Space (V : Type) extends Zero V, Add V, Sub V where
  comm (x y : V) : x + y = y + x
  assoc (x y z : V) : (x + y) + z = x + (y + z)
  az (x : V) : x + 0 = x
  cancel (x y : V) : (x + y) - y = x
  undo (x y : V) : (x - y) + y = x

variable {F G U V : Type} [Space F] [Space G] [Space U] [Space V]

namespace Space

theorem za (x : V) : 0 + x = x := (comm _ _).trans (az _)
theorem sub_zero (x : V) : x - 0 = x := by
  have h := cancel x 0
  rwa [az] at h
theorem sub_self (x : V) : x - x = 0 := by
  have h := cancel 0 x
  rwa [za] at h
theorem add_cancel (x y : V) : (x + y) - x = y := by rw [comm, cancel]
theorem sub_eq (x y z : V) : x - y = z ↔ x = z + y := by
  constructor
  · intro h; rw [← h, undo]
  · intro h; rw [h, cancel]
theorem balance {x y z w : V} (h : x + y = z + w) : z - x = y - w := by
  apply (sub_eq ..).2
  have t := congrArg (fun u => u - w) h.symm
  change z + w - w = x + y - w at t
  rw [cancel] at t
  rw [t, sub_eq, comm x y, assoc, comm x w, ← assoc, undo]
theorem sub_diff (x y z : V) : (x - y) - (x - z) = z - y := by
  apply (sub_eq ..).2
  apply (sub_eq ..).2
  rw [assoc, comm (x-z) y, ← assoc, undo, comm, undo]

end Space

open Space

structure Lin (X Y : Type) [Space X] [Space Y] where
  fn : X → Y
  zero : fn 0 = 0
  add : ∀ x y, fn (x + y) = fn x + fn y

instance : CoeFun (Lin F G) (fun _ => F → G) := ⟨Lin.fn⟩

theorem Lin.sub (A : Lin F G) (x y : F) : A (x - y) = A x - A y := by
  symm
  rw [sub_eq, ← A.add, undo]

/-- In the real-data application, rf = B† A_F† and rg = A_G†.
For a continued factor one can supply the corresponding continued rows. -/
structure Row (F G U : Type) [Space F] [Space G] [Space U] where
  P : Lin F F
  Q : Lin G G
  B : Lin F F
  af : Lin F U
  ag : Lin G U
  rf : Lin U F
  rg : Lin U G
  projP : ∀ x, P (P x) = P x
  projQ : ∀ z, Q (Q z) = Q z

namespace Row

variable (r : Row F G U)

def H (z : G) : G := z - r.Q z
def act (x : F) (z : G) := r.af (r.B x) + r.ag z
def Z (u : U) := r.act (r.P (r.rf u)) (r.Q (r.rg u))

/-- Fixed-space Gram ΠR†RΠ + 1−Π, including the unused components. -/
def completed (v : F × G) : F × G :=
  let u := r.act (r.P v.1) (r.Q v.2)
  (r.P (r.rf u) + (v.1 - r.P v.1), r.Q (r.rg u) + (v.2 - r.Q v.2))

theorem completed_restricted {x : F} {z : G} (hx : r.P x = x) (hz : r.Q z = z) :
    r.completed (x,z) =
      (r.P (r.rf (r.act x z)), r.Q (r.rg (r.act x z))) := by
  simp only [completed, hx, hz, sub_self, az]

theorem QH (z : G) : r.Q (r.H z) = 0 := by rw [H, Lin.sub, r.projQ, sub_self]
theorem HQ (z : G) : r.H (r.Q z) = 0 := by rw [H, r.projQ, sub_self]

end Row

/-- Only a right inverse of the first Gram and injectivity of the
completed second Gram are required. No physical plus inverse is supplied. -/
structure Gram (r : Row F G U) where
  N : Lin U U
  target : ∀ u, r.Z (N u) = u
  source : ∀ x y, r.completed x = r.completed y → x = y

namespace Gram
variable {r : Row F G U} (g : Gram r)

def K (u : U) : F := r.P (r.rf (g.N u))
def T (u : U) : G := r.Q (r.rg (g.N u))

theorem K_add (u v : U) : g.K (u+v) = g.K u + g.K v := by simp only [K, Lin.add]
theorem T_add (u v : U) : g.T (u+v) = g.T u + g.T v := by simp only [T, Lin.add]
theorem K_sub (u v : U) : g.K (u-v) = g.K u - g.K v := by simp only [K, Lin.sub]
theorem T_sub (u v : U) : g.T (u-v) = g.T u - g.T v := by simp only [T, Lin.sub]
theorem K_in (u : U) : r.P (g.K u) = g.K u := r.projP _
theorem T_in (u : U) : r.Q (g.T u) = g.T u := r.projQ _
theorem right_inverse (u : U) : r.act (g.K u) (g.T u) = u := g.target u

theorem left_inverse {x : F} {z : G} (hx : r.P x = x) (hz : r.Q z = z) :
    (g.K (r.act x z), g.T (r.act x z)) = (x,z) := by
  apply g.source
  rw [r.completed_restricted (g.K_in _) (g.T_in _), g.right_inverse,
      r.completed_restricted hx hz]

theorem solve_iff (u : U) (x : F) (z : G) :
    r.P x = x ∧ r.Q z = z ∧ r.act x z = u ↔ x = g.K u ∧ z = g.T u := by
  constructor
  · rintro ⟨hx,hz,rfl⟩
    exact Prod.mk.inj (g.left_inverse hx hz).symm
  · rintro ⟨rfl,rfl⟩
    exact ⟨g.K_in _,g.T_in _,g.right_inverse _⟩

theorem on_fine (x : F) (hx : r.P x = x) :
    g.K (r.af (r.B x)) = x ∧ g.T (r.af (r.B x)) = 0 := by
  simpa only [Row.act, Lin.zero, az] using Prod.mk.inj (g.left_inverse hx r.Q.zero)

theorem on_coarse (z : G) :
    g.K (r.ag (r.Q z)) = 0 ∧ g.T (r.ag (r.Q z)) = r.Q z := by
  simpa only [Row.act, Lin.zero, za] using Prod.mk.inj (g.left_inverse r.P.zero (r.projQ z))

/-- Rectangular (5)–(7). The particle end here is E_p†, the hole end
is E_h. A removal is passed as a covector, preserving its input order. -/
def M (x : F) := r.B (g.K (r.af x))
def particle (x : F) := g.T (r.af x)
def hole (z : G) := r.B (g.K (r.ag (r.H z)))
def graph (z : G) := 0 - g.T (r.ag (r.H z))

theorem hole_full (z : G) : g.hole z = r.B (g.K (r.ag z)) := by
  rw [hole, Row.H, Lin.sub, K_sub, (g.on_coarse z).1, sub_zero]

theorem graph_full (z : G) : g.graph z = r.Q z - g.T (r.ag z) := by
  rw [graph, Row.H, Lin.sub, T_sub, (g.on_coarse z).2]
  rw [← sub_self (g.T (r.ag z)), sub_diff]

theorem graph_in (z : G) : r.Q (g.graph z) = g.graph z := by
  rw [graph,Lin.sub,r.Q.zero,g.T_in]

theorem graph_zero (z : G) : g.graph (r.Q z) = 0 := by
  rw [graph_full,r.projQ,(g.on_coarse z).2,sub_self]

theorem graph_square (z : G) : g.graph (g.graph z) = 0 := by
  have h := g.graph_zero (g.graph z)
  rwa [g.graph_in] at h

theorem graph_eliminate (z : G) : g.T (r.ag z) = r.Q z - g.graph z := by
  rw [graph_full]
  symm
  rw [sub_eq,comm,undo]

theorem oblique (x : F) : g.M (g.M x) = g.M x := by
  unfold M
  rw [(g.on_fine _ (g.K_in _)).1]

theorem occupied_range (x : F) : g.M (r.B (r.P x)) = r.B (r.P x) := by
  rw [M,(g.on_fine _ (r.projP _)).1]

theorem occupied_image (x : F) : ∃ y, r.P y = y ∧ g.M x = r.B y :=
  ⟨g.K (r.af x),g.K_in _,rfl⟩

theorem hole_occupied (z : G) : g.M (g.hole z) = g.hole z := by
  rw [M,hole_full,(g.on_fine _ (g.K_in _)).1]

theorem particle_in (x : F) : r.Q (g.particle x) = g.particle x := g.T_in _

theorem particle_kills (x : F) : g.particle (g.M x) = 0 :=
  (g.on_fine _ (g.K_in _)).2

theorem particle_survives (x : F) : g.particle (x - g.M x) = g.particle x := by
  unfold particle
  rw [Lin.sub,T_sub]
  exact (congrArg (fun z => g.T (r.af x) - z) (g.particle_kills x)).trans (sub_zero _)

theorem hole_on_Q (z : G) : g.hole (r.Q z) = 0 := by
  rw [hole_full,(g.on_coarse z).1,r.B.zero]

theorem disjoint_ends (x : F) : g.hole (g.particle x) = 0 := by
  have h := g.hole_on_Q (g.particle x)
  rwa [g.particle_in] at h

/-- Pass the surviving part of an arbitrary creation. No projection
onto fine particles is applied to x before the split. -/
theorem raw_creation (x : F) : r.af (x - g.M x) = r.ag (g.particle x) := by
  have h := g.right_inverse (r.af x)
  unfold Row.act at h
  rw [Lin.sub, M, particle, sub_eq, comm]
  exact h.symm

/-- For y = y₀†, this is the functional y₀† B K on U. -/
def through (y : Lin F V) (u : U) : V := y (r.B (g.K u))
def removal (y : Lin F V) (z : G) : V := y (g.hole z)

theorem raw_removal (y : Lin F V) (x : F) (z : G) :
    g.through y (r.af x) = y (g.M x) ∧ g.through y (r.ag z) = g.removal y z := by
  constructor
  · rfl
  · rw [removal,hole_full]; rfl

theorem removal_kills_particle (y : Lin F V) (x : F) :
    g.removal y (g.particle x) = 0 := by rw [removal,disjoint_ends,Lin.zero]

theorem opposite_orders (y : Lin F V) (x : F) :
    y (g.M x) + y (x - g.M x) = y x := by rw [← Lin.add,comm,undo]

theorem split_disjoint (y : Lin F V) (x : F) : y (g.M (x - g.M x)) = 0 := by
  have h : g.M (x - g.M x) = g.M x - g.M (g.M x) := by
    unfold M
    rw [Lin.sub,K_sub,Lin.sub]
  rw [h,g.oblique,sub_self,Lin.zero]

variable {s : Row F G U} (h : Gram s)

/-- Inverse difference with moving projections and full target spaces.
The extra left identity here holds for an actual Gram inverse. -/
theorem resolvent_change (left : ∀ u, h.N (s.Z u) = u) (u : U) :
    g.N u - h.N u = h.N (s.Z (g.N u) - r.Z (g.N u)) := by
  rw [Lin.sub, left, g.target]

/-- For fixed projections, a change of either column is measured on
the OLD solution and solved with the NEW inverse. -/
def defect (u : U) := s.act (g.K u) (g.T u) - u

theorem row_change (p : s.P = r.P) (q : s.Q = r.Q) (u : U) :
    g.K u - h.K u = h.K (g.defect (s := s) u) ∧
    g.T u - h.T u = h.T (g.defect (s := s) u) := by
  have hp : s.P (g.K u) = g.K u := by rw [p, g.K_in]
  have hq : s.Q (g.T u) = g.T u := by rw [q, g.T_in]
  obtain ⟨hk,ht⟩ := Prod.mk.inj (h.left_inverse hp hq)
  rw [defect,h.K_sub,h.T_sub,hk,ht]
  exact ⟨rfl,rfl⟩

end Gram

/-- Finite multiplicative perturbation B₁ = (1+D) B₀ on the occupied input.
No commutativity with a band, an augmented map or an inverse is used. -/
structure Change (r s : Row F G U) (D : Lin F F) : Prop where
  fine : s.P = r.P
  coarse : s.Q = r.Q
  af : s.af = r.af
  ag : s.ag = r.ag
  shift : ∀ x, r.P x = x → s.B x = r.B x + D (r.B x)

namespace Change

variable {r s : Row F G U} {D : Lin F F} (c : Change r s D) (g : Gram r) (h : Gram s)
include c

theorem defect_at (u : U) : g.defect (s := s) u = s.af (D (r.B (g.K u))) := by
  have ha := g.right_inverse u
  unfold Row.act at ha
  rw [Gram.defect,Row.act,c.shift _ (g.K_in _),Lin.add,c.ag,c.af]
  rw [assoc,comm (r.af (D _)),← assoc,ha,add_cancel]

theorem T_change (u : U) : g.T u - h.T u = h.particle (D (r.B (g.K u))) := by
  rw [(g.row_change h c.fine c.coarse u).2, c.defect_at]
  rfl

theorem BK_change (u : U) :
    s.B (h.K u) - r.B (g.K u) = D (r.B (g.K u)) - h.M (D (r.B (g.K u))) := by
  have hk := (g.row_change h c.fine c.coarse u).1
  rw [c.defect_at,sub_eq,comm] at hk
  have t := congrArg s.B.fn hk
  rw [c.shift _ (g.K_in u), Lin.add] at t
  exact balance t

/-- Exact two-field secants. Dividing by a scalar variation and taking
a limit, when justified, gives the graph derivative of rectangular (8). -/
theorem graph_change (z : G) :
    h.graph z - g.graph z = h.particle (D (g.hole z)) := by
  rw [h.graph_full,g.graph_full,c.coarse,c.ag,sub_diff,c.T_change,g.hole_full]

theorem particle_change (x : F) :
    g.particle x - h.particle x = h.particle (D (g.M x)) := by
  change g.T (r.af x) - h.T (s.af x) = _
  rw [c.af,c.T_change]
  rfl

theorem hole_change (z : G) :
    h.hole z - g.hole z = D (g.hole z) - h.M (D (g.hole z)) := by
  rw [h.hole_full,g.hole_full,c.ag,c.BK_change]

theorem oblique_change (x : F) :
    h.M x - g.M x = D (g.M x) - h.M (D (g.M x)) := by
  change s.B (h.K (s.af x)) - r.B (g.K (r.af x)) = _
  rw [c.af,c.BK_change]
  rfl

end Change

namespace ZeroAlias

scoped instance productSpace : Space (F × G) where
  zero := (0,0)
  add a b := (a.1+b.1,a.2+b.2)
  sub a b := (a.1-b.1,a.2-b.2)
  comm a b := Prod.ext (comm a.1 b.1) (comm a.2 b.2)
  assoc a b c := Prod.ext (assoc a.1 b.1 c.1) (assoc a.2 b.2 c.2)
  az a := Prod.ext (az a.1) (az a.2)
  cancel a b := Prod.ext (cancel a.1 b.1) (cancel a.2 b.2)
  undo a b := Prod.ext (undo a.1 b.1) (undo a.2 b.2)

/-- V carries one principal chirality, W all nonprincipal aliases of one
chirality. Group each fine block as (plus, minus). -/
abbrev Fine (V W : Type) := (V × V) × (W × W)
abbrev Coarse (V : Type) := V × V
abbrev Target (V W : Type) := (V × W) × V

variable {W : Type} [Space W]
variable {r : Row (Fine V W) (Coarse V) (Target V W)}

/-- Undressed free data at p=0. Only the principal coefficient survives
in S†. Here t and tc act by t₀ and its conjugate, with inverses ti,tci.
X is the graph on the remaining aliases. No X at the pole is assumed. -/
structure Pole (r : Row (Fine V W) (Coarse V) (Target V W)) where
  X : Lin W W
  t : Lin V V
  tc : Lin V V
  ti : Lin V V
  tci : Lin V V
  right : ∀ v, t (ti v) = v
  left : ∀ v, ti (t v) = v
  rightc : ∀ v, tc (tci v) = v
  leftc : ∀ v, tci (tc v) = v
  fine : ∀ f, r.P f = f ↔ f.1.1 = 0 ∧ f.2.2 = X f.2.1
  coarse : ∀ z, r.Q z = (z.1,0)
  bare : ∀ f, r.B f = f
  af : ∀ f, r.af f = ((f.1.1,f.2.1),tc f.1.2)
  ag : ∀ z, r.ag z = ((t z.1,0),z.2)

namespace Pole
variable (a : Pole r)

def finePart (u : Target V W) : Fine V W :=
  ((0,a.tci u.2),(u.1.2,a.X u.1.2))

def coarsePart (u : Target V W) : Coarse V := (a.ti u.1.1,0)

/-- Solve on the target directly, without an assumed inverse. -/
theorem solve (u : Target V W) :
    r.P (a.finePart u) = a.finePart u ∧
    r.Q (a.coarsePart u) = a.coarsePart u ∧
    r.act (a.finePart u) (a.coarsePart u) = u := by
  refine ⟨(a.fine _).2 ⟨rfl,rfl⟩,a.coarse _,?_⟩
  rw [Row.act,a.bare,a.af,a.ag]
  change ((0 + a.t (a.ti u.1.1),u.1.2 + 0),a.tc (a.tci u.2) + 0) = u
  rw [a.right,a.rightc,za,az,az]

theorem recover {x : Fine V W} {z : Coarse V} (hx : r.P x = x) (hz : r.Q z = z) :
    a.finePart (r.act x z) = x ∧ a.coarsePart (r.act x z) = z := by
  obtain ⟨hp,hm⟩ := (a.fine _).1 hx
  have hq : 0 = z.2 := congrArg Prod.snd ((a.coarse z).symm.trans hz)
  rw [Row.act,a.bare,a.af,a.ag]
  change ((0,a.tci (a.tc x.1.2 + z.2)),(x.2.1 + 0,a.X (x.2.1 + 0))) = x ∧
    (a.ti (x.1.1 + a.t z.1),0) = z
  rw [← hq,hp,az,az,za,a.leftc,a.left,← hm]
  exact ⟨Prod.ext (Prod.ext hp.symm rfl) rfl, Prod.ext rfl hq⟩

variable (g : Gram r)

theorem identify_K (u : Target V W) : g.K u = a.finePart u :=
  (((g.solve_iff _ _ _).1 (a.solve u)).1).symm

theorem identify_T (u : Target V W) : g.T u = a.coarsePart u :=
  (((g.solve_iff _ _ _).1 (a.solve u)).2).symm

theorem raw_particle (x : Fine V W) : g.particle x = (a.ti x.1.1,0) := by
  rw [Gram.particle,a.identify_T,a.af]
  rfl

theorem raw_hole (z : Coarse V) : g.hole z = ((0,a.tci z.2),(0,0)) := by
  rw [g.hole_full,a.bare,a.identify_K,a.ag]
  simp only [finePart,Lin.zero]

theorem raw_covector (y : Lin (Fine V W) F) (z : Coarse V) :
    g.removal y z = y ((0,a.tci z.2),(0,0)) := by
  rw [Gram.removal,a.raw_hole]

theorem internal (x : Fine V W) : g.M x = ((0,x.1.2),(x.2.1,a.X x.2.1)) := by
  rw [Gram.M,a.bare,a.identify_K,a.af]
  simp only [finePart,a.leftc]

include a in
theorem zero_graph (z : Coarse V) : g.graph z = 0 := by
  rw [g.graph_full,a.coarse,a.identify_T,a.ag]
  simp only [coarsePart,a.left,sub_self]

end Pole
end ZeroAlias
end Rectangular
