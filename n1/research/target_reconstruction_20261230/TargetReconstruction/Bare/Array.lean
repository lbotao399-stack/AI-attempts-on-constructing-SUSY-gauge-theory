import TargetReconstruction.Bare.Nodes

namespace TargetReconstruction
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap ComplexConjugate
noncomputable section

namespace BareArray

abbrev Mat := Matrix (Fin 4) (Fin 4) ℤ
abbrev Q := (Field → ℂ) ⧸ symmetricLabels
abbrev R := Q × Bare

lemma minus_angle : RightAngle (-1) (-1) := by
  have e : (-1 : SL2).val ∈ unitaryGroup (Fin 2) ℂ := by simp [mem_unitaryGroup_iff]
  exact ⟨e, e, 1, fun y => by simp, fun μ ν => by by_cases h : μ = ν <;> simp [Matrix.one_apply, h]⟩

lemma one_angle : RightAngle 1 1 := by
  have e : (1 : SL2).val ∈ unitaryGroup (Fin 2) ℂ := by simp
  exact ⟨e, e, 1, fun y => by simp, fun μ ν => by by_cases h : μ = ν <;> simp [Matrix.one_apply, h]⟩

def bar := Matrix.SpecialLinearGroup.map (n := Fin 2) (starRingEnd ℂ)

lemma bar_unit {A : SL2} (h : A.val ∈ unitaryGroup (Fin 2) ℂ) :
    (bar A).val ∈ unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  have e := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℂ => conj (m i j))
    (Matrix.mem_unitaryGroup_iff.mp h)
  change ((A.val.map conj) * star (A.val.map conj)) i j = _
  simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, apply_ite] using e

structure Angles : Prop where
  matrix : AngleMatrix
  entries : AngleEntries
  group : AngleGroup

def G (c : Angles) : Subgroup (SL2 × SL2) where
  carrier := {g | RightAngle g.1 g.2}
  one_mem' := one_angle
  mul_mem' := fun h k => c.group.1 _ _ _ _ h k
  inv_mem' := fun h => c.group.2.1 _ _ h

variable {c : Angles}

def mat (g : G c) : Mat := (c.matrix _ _ g.property).choose

lemma turns (g : G c) : Turns g.val.1 g.val.2 ((mat g).map Int.cast) :=
  (c.matrix _ _ g.property).choose_spec.1

lemma unique (g : G c) {M : Mat} (h : Turns g.val.1 g.val.2 (M.map Int.cast)) :
    mat g = M := ((c.matrix _ _ g.property).choose_spec.2 M h).symm

lemma mat_one : mat (1 : G c) = 1 := by
  apply unique
  change Turns 1 1 ((1 : Mat).map Int.cast)
  rw [Matrix.map_one _ (by simp) (by simp)]
  intro y
  simp

lemma mat_mul (g h : G c) : mat (g * h) = mat g * mat h :=
  unique _ (c.group.2.2.1 _ _ _ _ _ _ (turns g) (turns h))

lemma bar_bar (A : SL2) : bar (bar A) = A := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  exact star_star _

def exchange (g : G c) : G c := by
  have h : RightAngle g.val.1 g.val.2 := g.property
  refine ⟨(bar g.val.2, bar g.val.1), bar_unit h.2.1, bar_unit h.1,
    (flipMatrix * mat g * flipMatrix).map Int.cast,
    c.group.2.2.2.1 _ _ _ _ _ rfl rfl (turns g), ?_⟩
  obtain ⟨_, _, σ, s, hs, hm⟩ := c.entries _ _ _ h (turns g)
  intro i j
  simp only [Matrix.map_apply, flipMatrix, mul_diagonal, diagonal_mul, hm]
  rcases hs j with hj|hj <;> simp only [hj] <;> split_ifs <;> norm_num

lemma mat_exchange (g : G c) : mat (exchange g) = flipMatrix * mat g * flipMatrix :=
  unique _ (c.group.2.2.2.1 _ _ _ _ _ rfl rfl (turns g))

@[simp] lemma exchange_one : exchange (1 : G c) = 1 :=
  Subtype.ext (Prod.ext (map_one bar) (map_one bar))

@[simp] lemma exchange_mul (g h : G c) : exchange (g * h) = exchange g * exchange h :=
  Subtype.ext (Prod.ext (map_mul bar g.val.2 h.val.2) (map_mul bar g.val.1 h.val.1))

@[simp] lemma exchange_exchange (g : G c) : exchange (exchange g) = g :=
  Subtype.ext (Prod.ext (bar_bar _) (bar_bar _))

/-- Normal form θ^e g, with g a right angle. -/
structure E (c : Angles) where
  g : G c
  e : Bool

instance : Finite (E c) := by
  letI : Finite (G c) := c.group.2.2.2.2.to_subtype
  exact Finite.of_injective (fun a : E c => (a.g, a.e)) (by rintro ⟨g,i⟩ ⟨h,j⟩; simp)

instance : One (E c) := ⟨⟨1, false⟩⟩
instance : Mul (E c) := ⟨fun a b => ⟨(if b.e then exchange a.g else a.g) * b.g, a.e ^^ b.e⟩⟩
instance : Inv (E c) := ⟨fun a => ⟨if a.e then exchange (a.g⁻¹) else a.g⁻¹, a.e⟩⟩

lemma mul_def (g h : G c) (i j : Bool) :
    (⟨g,i⟩ : E c) * ⟨h,j⟩ = ⟨(if j then exchange g else g) * h, i ^^ j⟩ := rfl

instance : Group (E c) := Group.ofLeftAxioms
  (by rintro ⟨g,i⟩ ⟨h,j⟩ ⟨k,l⟩; cases j <;> cases l <;> simp [mul_def, mul_assoc])
  (by rintro ⟨g,i⟩; change (⟨1,false⟩ : E c) * _ = _; cases i <;> simp [mul_def])
  (by
    rintro ⟨g,i⟩
    change (⟨if i then exchange (g⁻¹) else g⁻¹,i⟩ : E c) * _ = ⟨1,false⟩
    cases i <;> simp [mul_def])

def scalar : E c →* (ℂ ≃+* ℂ) where
  toFun a := if a.e then starRingAut else 1
  map_one' := rfl
  map_mul' := by
    rintro ⟨g, _|_⟩ ⟨h, _|_⟩ <;> apply RingEquiv.ext <;> intro z
    · rfl
    · rfl
    · rfl
    · exact (star_star z).symm

def reflect : E c := ⟨1,true⟩

open Classical in
def turn (p : SL2 × SL2) : E c :=
  if h : RightAngle p.1 p.2 then ⟨⟨p,h⟩,false⟩ else 1

lemma turn_eq {A B : SL2} (h : RightAngle A B) :
    (turn (A,B) : E c) = ⟨⟨(A,B),h⟩,false⟩ := dif_pos h

lemma turn_mul (A B A' B' : SL2) (h : RightAngle A B) (k : RightAngle A' B') :
    (turn (A * A', B * B') : E c) = turn (A,B) * turn (A',B') := by
  rw [turn_eq h, turn_eq k, turn_eq (c.group.1 _ _ _ _ h k)]
  rfl

lemma reflect_sq : (reflect : E c) * reflect = 1 := by
  change _ = (⟨1,false⟩ : E c)
  simp [reflect, mul_def]

lemma reflect_turn (A B A' B' : SL2) (h : RightAngle A B)
    (ha : IsConj B A') (hb : IsConj A B') :
    (reflect : E c) * turn (A,B) = turn (A',B') * reflect := by
  have ea : A' = bar B := Subtype.ext ha
  have eb : B' = bar A := Subtype.ext hb
  subst A' B'
  let g : G c := ⟨(A,B),h⟩
  have k : RightAngle (bar B) (bar A) := (exchange g).property
  rw [turn_eq h, turn_eq k]
  change reflect * (⟨g,false⟩ : E c) = ⟨exchange g,false⟩ * reflect
  simp [reflect, mul_def]

lemma normal (a : E c) : ∃ A B, RightAngle A B ∧
    (a = turn (A,B) ∨ a = reflect * turn (A,B)) := by
  obtain ⟨g,i⟩ := a
  refine ⟨_, _, g.property, ?_⟩
  rw [turn_eq g.property]
  cases i <;> simp [reflect, mul_def]

def b : (Field → ℂ) →ₗ[ℂ] R := (LinearMap.inl ℂ Q Bare).comp symmetricLabels.mkQ
def ι : Bare →ₗ[ℂ] R := LinearMap.inr ℂ Q Bare

lemma sum_eq (u : Field → ℂ) (v : Bare) : b u + ι v = (symmetricLabels.mkQ u, v) := by
  change (symmetricLabels.mkQ u, (0 : Bare)) + ((0 : Q), v) = _
  simp

lemma labels (w : R) : ∃ u v, w = b u + ι v := by
  obtain ⟨q,v⟩ := w
  obtain ⟨u,rfl⟩ := symmetricLabels.mkQ_surjective q
  exact ⟨u,v,(sum_eq u v).symm⟩

lemma direct (u : Field → ℂ) (v : Bare) :
    b u + ι v = 0 ↔ u ∈ symmetricLabels ∧ v = 0 := by
  rw [sum_eq, Prod.mk_eq_zero]
  exact and_congr (Submodule.Quotient.mk_eq_zero symmetricLabels) Iff.rfl

lemma countable (n : BareCountable) : ∃ f : ℕ → R, Submodule.span ℂ (Set.range f) = ⊤ := by
  obtain ⟨a, ha⟩ := n
  obtain ⟨k, d, hd⟩ := Module.Finite.exists_fin (R := ℂ) (M := Field → ℂ)
  have hc := ((Set.countable_range d).image b).union ((Set.countable_range a).image ι)
  obtain ⟨f,hf⟩ := hc.exists_eq_range ⟨ι (a 0), Or.inr ⟨_, ⟨0,rfl⟩, rfl⟩⟩
  refine ⟨f, ?_⟩
  rw [← hf, Submodule.span_union, ← Submodule.map_span, ← Submodule.map_span, ha, hd]
  apply top_unique
  intro w _
  obtain ⟨u,v,rfl⟩ := labels w
  exact Submodule.mem_sup.mpr ⟨_, ⟨u, Submodule.mem_top, rfl⟩, _, ⟨v, Submodule.mem_top, rfl⟩, rfl⟩

/-- The two maps on the bare summand and their compatibility with the label action. -/
structure Maps (c : Angles) where
  t : G c → Bare →ₗ[ℂ] Bare
  j : Bare →ₛₗ[starRingEnd ℂ] Bare
  turned : ∀ (g : G c) v w, BareTurned g.val.1 g.val.2 v w ↔ w = t g v
  reflected : ∀ v w, BareReflected v w ↔ w = j v
  t_one : t 1 = LinearMap.id
  t_mul : ∀ g h, t (g * h) = t g ∘ₗ t h
  j_sq : ∀ v, j (j v) = v
  swap : ∀ g v, j (t g v) = t (exchange g) (j v)
  law : LabelGroup
  stable : SymmetricStable

lemma maps_exist (c : Angles) (t : BareTurnMap) (θ : BareAdjointMap)
    (l : LabelGroup) (s : SymmetricStable) : Nonempty (Maps c) := by
  obtain ⟨t,ht,ht1,htm⟩ := t
  obtain ⟨j,hj,hjj,hjt⟩ := θ
  refine ⟨⟨fun g => t g.val.1 g.val.2, j, fun g => ht _ _ g.property, hj, ht1,
    fun g h => htm _ _ _ _ g.property h.property, hjj, ?_, l, s⟩⟩
  intro g v
  exact (ht _ _ (exchange g).property _ _).mp
    (hjt _ _ (bar g.val.2) (bar g.val.1) g.property rfl rfl _ _ ((ht _ _ g.property _ _).mpr rfl))

namespace Maps
variable (d : Maps c)

def rot (g : G c) : R →ₗ[ℂ] R :=
  (symmetricLabels.mapQ symmetricLabels (labelTurn g.val.1 g.val.2 (mat g))
    (fun u h => d.stable.1 _ _ _ u h)).prodMap (d.t g)

def adj : R →ₛₗ[starRingEnd ℂ] R :=
  let a : (Field → ℂ) →ₛₗ[starRingEnd ℂ] (Field → ℂ) :=
    { toFun := labelAdjoint
      map_add' := d.law.2.2.2.1
      map_smul' := d.law.2.2.2.2.1 }
  let q := symmetricLabels.mapQ symmetricLabels a (fun u h => d.stable.2 u h)
  { toFun w := (q w.1, d.j w.2)
    map_add' := fun _ _ => Prod.ext (map_add q _ _) (map_add d.j _ _)
    map_smul' := fun _ _ => Prod.ext (map_smulₛₗ q _ _) (map_smulₛₗ d.j _ _) }

lemma rot_pair (g : G c) (u : Field → ℂ) (v : Bare) :
    d.rot g (symmetricLabels.mkQ u, v) =
      (symmetricLabels.mkQ (labelTurn g.val.1 g.val.2 (mat g) u), d.t g v) := rfl

lemma adj_pair (u : Field → ℂ) (v : Bare) :
    d.adj (symmetricLabels.mkQ u, v) = (symmetricLabels.mkQ (labelAdjoint u), d.j v) := rfl

lemma rot_one (w : R) : d.rot 1 w = w := by
  obtain ⟨u,v,rfl⟩ := labels w
  rw [sum_eq, rot_pair, mat_one, d.t_one]
  change (symmetricLabels.mkQ (labelTurn 1 1 1 u), v) = _
  rw [d.law.1]
  rfl

lemma rot_mul (g h : G c) (w : R) : d.rot (g*h) w = d.rot g (d.rot h w) := by
  obtain ⟨u,v,rfl⟩ := labels w
  rw [sum_eq, rot_pair, rot_pair, rot_pair, mat_mul, d.t_mul]
  exact Prod.ext (congrArg (fun f : (Field → ℂ) →ₗ[ℂ] (Field → ℂ) => symmetricLabels.mkQ (f u))
    (d.law.2.1 g.val.1 g.val.2 h.val.1 h.val.2 (mat g) (mat h))) rfl

lemma adj_sq (w : R) : d.adj (d.adj w) = w := by
  obtain ⟨u,v,rfl⟩ := labels w
  rw [sum_eq, adj_pair, adj_pair, d.law.2.2.2.2.2.1, d.j_sq]

lemma adj_rot (g : G c) (w : R) : d.adj (d.rot g w) = d.rot (exchange g) (d.adj w) := by
  obtain ⟨u,v,rfl⟩ := labels w
  rw [sum_eq, rot_pair, adj_pair, adj_pair, rot_pair, mat_exchange, d.swap]
  exact Prod.ext (congrArg symmetricLabels.mkQ
    (d.law.2.2.2.2.2.2 _ _ (bar g.val.2) (bar g.val.1) _ g.property rfl rfl (turns g) u)) rfl

def act (a : E c) (w : R) : R := if a.e then d.adj (d.rot a.g w) else d.rot a.g w

lemma act_mul (a a' : E c) (w : R) : d.act (a*a') w = d.act a (d.act a' w) := by
  obtain ⟨g,i⟩ := a
  obtain ⟨h,j⟩ := a'
  cases i <;> cases j <;>
    simp [act, mul_def, rot_mul, adj_rot, adj_sq]

@[implicit_reducible] def action : DistribMulAction (E c) R where
  smul := d.act
  one_smul := d.rot_one
  mul_smul := d.act_mul
  smul_zero := by
    intro a
    change d.act a 0 = 0
    simp [act]
  smul_add := by
    intro a w w'
    change d.act a (w+w') = d.act a w + d.act a w'
    unfold act
    split <;> simp

lemma semilinear (a : E c) (z : ℂ) (w : R) :
    d.act a (z • w) = scalar a z • d.act a w := by
  obtain ⟨g,_|_⟩ := a
  · exact map_smul (d.rot g) z w
  · change d.adj (d.rot g (z • w)) = starRingEnd ℂ z • d.adj (d.rot g w)
    rw [map_smul, map_smulₛₗ]

lemma act_turn (A B : SL2) (h : RightAngle A B) (w : R) :
    d.act (turn (A,B)) w = d.rot ⟨(A,B),h⟩ w := by rw [turn_eq h]; rfl

lemma act_reflect (w : R) : d.act reflect w = d.adj w := by
  change d.adj (d.rot 1 w) = _
  rw [rot_one]

lemma turn_target (A B : SL2) (M : Mat) (h : RightAngle A B)
    (hm : Turns A B (M.map Int.cast)) (u : Field → ℂ) :
    d.act (turn (A,B)) (b u) = b (labelTurn A B M u) := by
  rw [act_turn _ _ _ h]
  let g : G c := ⟨(A,B),h⟩
  change d.rot g (symmetricLabels.mkQ u, 0) = (symmetricLabels.mkQ _, 0)
  rw [rot_pair, unique g hm, map_zero]

lemma adj_target (u : Field → ℂ) : d.act reflect (b u) = b (labelAdjoint u) := by
  rw [act_reflect]
  change d.adj (symmetricLabels.mkQ u, 0) = (symmetricLabels.mkQ _, 0)
  rw [adj_pair, map_zero]

lemma turn_bare (A B : SL2) (h : RightAngle A B) (v w : Bare) (e : BareTurned A B v w) :
    d.act (turn (A,B)) (ι v) = ι w := by
  rw [act_turn _ _ _ h, (d.turned ⟨(A,B),h⟩ v w).mp e]
  exact Prod.ext (map_zero (symmetricLabels.mapQ symmetricLabels (labelTurn A B (mat (c := c) ⟨(A,B),h⟩))
    (fun u hu => d.stable.1 _ _ _ u hu))) rfl

lemma adj_bare (v w : Bare) (e : BareReflected v w) : d.act reflect (ι v) = ι w := by
  rw [act_reflect, (d.reflected v w).mp e]
  have hz : labelAdjoint 0 = 0 := by simpa using d.law.2.2.2.1 0 0
  have h := d.adj_pair 0 v
  rw [hz, map_zero] at h
  exact h

lemma stable_b (a : E c) (u : Field → ℂ) : ∃ u', d.act a (b u) = b u' := by
  obtain ⟨A,B,h,ha⟩ := normal a
  obtain ⟨M,hm,_⟩ := c.matrix A B h
  rcases ha with rfl|rfl
  · exact ⟨_,d.turn_target _ _ _ h hm u⟩
  · rw [act_mul, d.turn_target _ _ _ h hm]
    exact ⟨_,d.adj_target _⟩

end Maps

abbrev Fields (N : ℕ+) := Lattice N → GaugeField (N*2) → Grassmann N

open Classical in
structure Reading (d : Maps c) (N : ℕ+) (Z : Matrix Field Field ℂ) (m : Bare →ₗ[ℂ] Bare) where
  Φ : R →ₗ[ℂ] Fields N
  tame : ∀ w x (l : Grassmann N →ₗ[ℂ] ℂ), Measurable (fun U => l (Φ w x U)) ∧
    ∃ C, ∀ U, ‖l (Φ w x U)‖ ≤ C
  parity : ∀ w x U, Φ (d.act (turn (-1,-1)) w) x U = gluinoParity (Φ w x U)
  step : ∀ μ w x U, stepGluino μ (Φ w x (stepLinks μ U)) =
    Φ (if AtSeam μ x then d.act (turn (-1,-1)) w else w) (x + unitStep μ) U
  target : ∀ l x U, Φ (b (Pi.single l 1)) x U = ∑ k, Z l k • latticeField x U k
  field : ∀ v x U, Φ (ι v) x U = bareField x U (m v)

lemma minus_turns : Turns (-1) (-1) ((1 : Mat).map Int.cast) := by
  rw [Matrix.map_one _ (by simp) (by simp)]
  intro y
  simp

lemma reading (d : Maps c) (r : BareReading) (z : TargetReading)
    (N : ℕ+) (Z : Matrix Field Field ℂ) (m : Bare →ₗ[ℂ] Bare)
    (hZ : ∀ l l', ¬ (l.fermionic ↔ l'.fermionic) → Z l l' = 0)
    (ha : ∀ ρ σ α k, Z (.strength ρ σ α) k = -Z (.strength σ ρ α) k)
    (hm : CommutesAt (-1) (-1) m) : Nonempty (Reading d N Z m) := by
  classical
  obtain ⟨L, ht, hk, hl, hs⟩ := z N Z hZ ha
  choose F hF using fun x => (r N x).1
  let B : Bare →ₗ[ℂ] Fields N := LinearMap.pi fun x => LinearMap.pi fun U => (F x U).comp m
  let Φ := (symmetricLabels.liftQ L (fun u hu => LinearMap.mem_ker.mpr (hk u hu))).coprod B
  have eval (u : Field → ℂ) (v : Bare) (x : Lattice N) (U : GaugeField (N*2)) :
      Φ (b u + ι v) x U = L u x U + bareField x U (m v) := by
    rw [sum_eq]
    exact congrArg (L u x U + ·) (hF x U (m v))
  let g : G c := ⟨(-1,-1),minus_angle⟩
  have mixed (v : Bare) : BareTurned (-1) (-1) (m v) (m (d.t g v)) :=
    hm _ _ ((d.turned g _ _).mpr rfl)
  have act (u : Field → ℂ) (v : Bare) :
      d.act (turn (-1,-1)) (b u + ι v) = b (labelTurn (-1) (-1) 1 u) + ι (d.t g v) := by
    rw [d.act_turn _ _ minus_angle, sum_eq, sum_eq]
    change d.rot g _ = _
    rw [d.rot_pair, unique g minus_turns]
  refine ⟨⟨Φ, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro w x l
    obtain ⟨u,v,rfl⟩ := labels w
    obtain ⟨el,C,hC⟩ := hl u x l
    obtain ⟨eb,D,hD⟩ := (r N x).2.1 (m v) l
    simp only [eval, map_add]
    exact ⟨el.add eb, C + D, fun U => (norm_add_le _ _).trans (add_le_add (hC U) (hD U))⟩
  · intro w x U
    obtain ⟨u,v,rfl⟩ := labels w
    rw [act, eval, eval, (hs u x U).1, ((r N x).2.2 _ _ U (mixed v)).1, map_add]
  · intro μ w x U
    obtain ⟨u,v,rfl⟩ := labels w
    rw [eval, map_add, (hs u x U).2 μ, ((r N x).2.2 _ _ U (mixed v)).2 μ, act]
    by_cases e : AtSeam μ x <;> simp only [e, if_true, if_false, eval]
  · intro l x U
    change L (Pi.single l 1) x U + B 0 x U = _
    rw [map_zero, ht]
    simp
  · intro v x U
    simpa using eval 0 v x U

end BareArray

open BareArray in
theorem bareArray_of (a1 : AngleMatrix) (a2 : AngleEntries) (a3 : AngleGroup) (t : BareTurnMap) (θ : BareAdjointMap) (n : BareCountable) (l : LabelGroup) (s : SymmetricStable) (r : BareReading) (z : TargetReading) : BareArray := by
  intro p N Z mix hZ ha hm
  let c : Angles := ⟨a1,a2,a3⟩
  obtain ⟨d⟩ := maps_exist c t θ l s
  letI := d.action
  let read := fun i j =>
    (reading d r z (N i j) (Z i j) (mix i j) (hZ i j) (ha i j) (hm i j)).some
  let X : RawArray p N Z :=
    { R := R
      E := E c
      countable := countable n
      s := scalar
      semilinear := d.semilinear
      turn := turn
      turn_mul := turn_mul
      turn_linear := by intro A B h; rw [turn_eq h]; rfl
      θ := reflect
      θ_conj := fun _ => rfl
      θ_sq := reflect_sq
      θ_turn := reflect_turn
      Φ := fun i j => (read i j).Φ
      tame := fun i j => (read i j).tame
      parity := fun i j => (read i j).parity
      step := fun i j => (read i j).step
      b := b
      stable := d.stable_b
      target := fun i j => (read i j).target }
  exact ⟨X, ι, labels, direct, normal, fun i j => (read i j).field,
    d.turn_bare, d.adj_bare, d.turn_target, d.adj_target⟩

end
end TargetReconstruction
