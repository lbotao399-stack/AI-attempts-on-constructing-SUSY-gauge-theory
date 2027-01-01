# Actual broad-old quarter-plane native source port (source-only)
2026-12-31. Scoped to exact actual selected lower physical W, in Cold2 namespace TargetReconstruction.Reconstruction.ActualSelected.PrePoint. See previously dual accepted graph note and erratum. No replay, current filesystem read-only. Root/Cold2 may extract these declarations. The concrete coordinate choice is target a=−e3,b=−e2; rotate planar 2 3 t with lift z(t/2),z(t/2), from exact target Rotation.IntegrateLifts.liftZ. Both axes' negative halves enter D. Other signed axes conjugate by actual old right angles; no high continuous rotation premise.

## 1. Literal word geometry and algebra
Use actual `Space`, `Test`, `Ops`, `HalfDisjoined`, `actualHalfReflect`, `WordN.pull`, `read` from ActualHalfDisjoinedOSCore432/PeriodBinding432. Exact coordinate isometry:
```lean
def actualOldQuarterIso (t : ℝ) : WordN.Iso where
  toFun x := !₂[x 0,x 1,Real.cos t*x 2-Real.sin t*x 3,
                         Real.sin t*x 2+Real.cos t*x 3]
  invFun x := !₂[x 0,x 1,Real.cos t*x 2+Real.sin t*x 3,
                         -Real.sin t*x 2+Real.cos t*x 3]
  map_add' x y := by ext j; fin_cases j <;> simp [mul_add] <;> ring
  map_smul' c x := by ext j; fin_cases j <;> simp <;> ring
  left_inv x := by
    ext j; fin_cases j <;> simp
    all_goals nlinarith [Real.sin_sq_add_cos_sq t]
  right_inv x := by
    ext j; fin_cases j <;> simp
    all_goals nlinarith [Real.sin_sq_add_cos_sq t]
  norm_map' x := by
    simp only [EuclideanSpace.norm_eq, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    congr 1
    simp [Fin.sum_univ_four]
    nlinarith [Real.sin_sq_add_cos_sq t]

def actualOldQuarterWord (o : Ops V) (t : ℝ) (w : Word V) : Word V :=
  w.map fun e => (o.rot (Rotation.Integration.z (t/2),
                       Rotation.Integration.z (t/2)) e.1,
                  WordN.pull (actualOldQuarterIso (-t)) e.2)

def actualOldD (w : Word V) : Prop :=
  HalfDisjoined w ∧ ∀ e∈w,∀ x∈tsupport e.2,x 2<0
abbrev ActualOldDWord (V : Type) [AddCommGroup V] [Module ℂ V] :=
  {w : Word V // actualOldD w}
```
This is exactly push of the physical target test under planar 2 3 t; check `Rotation.Integration.liftZ (t/2)`, `move`, `WordN.pull_apply`. The cos/sin proofs may require explicit `ring_nf` plus multiplication of sin²+cos² identity by x or x²; tactic text above untested. No alternate frame or rotation.
Actual `R_s R_t=R_(s+t)` by finite 2×2 trig and `zCircle.add`, `WordN.rot_mul`; `R_0=id`, inverse R_−t; actual word group law map composition. `actualOldQuarterWord` preserves Disjoined: compactness from iso pull support inclusion (WordN.pull_supp, same proof as actualHalfReflectCompact), disjointness by injective preimage. Exact `Turned` via liftZ and quaternion injectivity. Actual reflection identity on old quotient: `actualHalfReflect o (actualOldQuarterWord o s w) = actualOldQuarterWord o (-s) (actualHalfReflect o w)`, because mirror3 R_s=R_-s mirror3 (explicit map), star rot(z,z) = rot(conj z,conj z) star and conj z(t/2)=z(-t/2). If labels not literally quotient, use already proved null-slot replacement on actual same W, rather than equality of raw labels. On OLD physical null quotient this equality is literal.
Actual common old covariance law is exactly `∀ t w,Disjoined w → W (actualOldQuarterWord o t w)=W w` from lower-family rotations, not high. Input is this actual law and old star compatibility; do not assume the desired projected high counterpart.

## 2. LocalGroup exact actual producer signature
Let actual old broad half `read` from `actualSelectedHalfDisjoinedCompletion`, denseRange and exact hGram. Set
```lean
def actualOldQuarterReach (o : Ops V) (w : HalfDisjoinedWord (V:=V)) : Set ℝ :=
  {t | ∀ s∈Set.uIcc 0 t, HalfDisjoined (actualOldQuarterWord o s w.val)}

def actualOldQuarterVec (o : Ops V)
    (read : (HalfDisjoinedWord (V:=V)→₀ℂ)→ₗ[ℂ] H)
    (w : HalfDisjoinedWord (V:=V)) (t : ℝ) : H :=
  if h : HalfDisjoined (actualOldQuarterWord o t w.val)
  then read (.single ⟨actualOldQuarterWord o t w.val,h⟩ 1)
  else 0
```
The if outside half is merely a totalization for native LocalGroup; no evaluation there enters hypotheses or physical results. On J=Reach the half proof at endpoint follows by t∈uIcc 0 t. J contains0, OrdConnected by interval nesting and open: for each t in J, actual compact support at R_t has strict half margin, uniformly preserved on a neighborhood in angle, and every intermediate segment to nearby t' differs from original interval only at this endpoint. This is simpler than arbitrary connected-component API. Empty word J=univ. For old D word, x₂,x₃ both<0 on each support, moved x₃=sin s x₂+cos s x₃<0 on [0,c], c=π/2. Compact strict margins at endpoints extend to (−δ,c+δ); for small |s|, both moved coordinates remain negative, so still D. Uniform δ may depend on the word. Geometry applies to support via iso pull and exact inverse.
At t=0, `actualOldQuarterVec read w 0 = read (.single w 1)`, with proof irrelevance. Dense span range of those vectors follows by `Finsupp.range_linearCombination` and existing read denseRange: read x = Σ_w x(w) • read(single w 1) by linearity, every finite x in span. Exact `Recon.LocalGroup` declaration in Recon/Stmt/Poincare.lean. Invoke `Recon.localGroup H (HalfDisjoinedWord ...) (actualOldQuarterReach o) (actualOldQuarterVec o read) J_open_connected_zero hDense hGramSum hSmooth`. Here hGramSum is PROVED from the actual physical old W:
```lean
-- For s∈J_u,t∈J_v use exact hGram, then
-- W (actualHalfReflect o (R_s u) ++ R_t v)
-- = W (R_s (actualHalfReflect o(R_s u) ++ R_t v))
-- = W (actualHalfReflect o u ++ R_(s+t) v).
-- The first joined word is Disjoined by actualHalfReflectJoin;
-- the rotated read is disjoined too. No half predicate needed
-- after rotation of whole expression.
```
Thus equality for s+t=s'+t' without requiring R_(s+t)v itself half-positive. hSmooth proved from actual compact old profile seminorm on fixed disjoint envelopes at each t0, actual finite-dimensional polynomial Ops orbit (Ops.finite/polynomial; fixed finite basis), ordinary C∞ compact coordinate rotation composition into fixed C^r seminorm, multilinearity. This is the exact prior accepted source; native analytic compact-uniform derivatives still need registration. Alternative already old reconstructed point smoothness and actual W integral, compact disjoint envelope DCT (no higher points). LocalGroup supplies `Flow.u z.re (actualOldQuarterVec ... w z.im)` differentiability on z.im∈J for all broad old words. No existing ordered Pieces.boosts call.

## 3. Focused dense-range/Cayley algebra source using actual old quarter vectors
The earliest remaining native analytic leaf is the scalar strip floor glue and density for actual D-word range. For each actual old D word, put c=π/2, `y=` actual read at angle0, `y'=` actual read at angle c. If an x has `∀w : ActualOldDWord, ⟪x,y' w±I•y w⟫=0`, form scalar f(z)=⟪x,Flow.u z.re v_w z.im⟫. On −δ<Im z<c+δ holomorphic by `innerSL ℂ x` continuous linear composition and actual LocalGroup above. For small real θ the rotated word remains D; using literal word group law, f(i(θ+c))=λ f(iθ), λ=∓I. Existing `Recon.Compose.Moves.strip_eq` proof generalizes its final evaluation to any z in strip (it already uses `analyticOnNhd`, open convex strip and identity theorem). Thus on overlap f(z+ic)=λ f(z). Entire extension explicit:
```lean
def actualQuarterScalarExtend (c : ℝ) (λ : ℂ) (f : ℂ→ℂ) (z : ℂ) : ℂ :=
  let n : ℤ := ⌊z.im/c⌋
  λ^n * f (z-(n:ℂ)*(c:ℂ)*Complex.I)
```
This uses the same actual f, no arbitrary extension. `Int.floor_le`, `Int.lt_floor_add_one` give remainder 0≤Im<c. At boundary, nearby points have integer floor n or n−1; choose local holomorphic branch λ^n f(z−inc), identity from overlap gives equality also when n−1. Away from boundary floor locally constant. Hence differentiable everywhere. Uniform bound from Flow unitary norm and compact θ∈[0,c] norm continuity, |λ|=1; Mathlib.Analysis.Complex.Liouville `Differentiable.apply_eq_apply_of_bounded` or `exists_const_forall_eq_of_bounded` gives constant. Floor shifts by+1 under z→z+ic ⇒ constant equals λ const ⇒ zero. This leaves x orthogonal to all y; D span dense by old cone tangent-translation analytic tube (actual old word translate along −e2 eventually enters D, shorten common a margin). Both plus/minus spans dense by Hilbert orthogonal complement. 
Native final algebra can use exact donor theorem `Recon.unitaryOfGram` (Proof/StripTools). Below declaration binds concrete actual quarter old words by y=read(single w) and y'=read(single rotated w c), not generic graph:
```lean
-- Exact scalar pairing core, no unbounded operators.
theorem actualOldQuarterCayleyPair
    (y y' : ActualOldDWord V → H)
    (hSym : ∀ i j, ⟪y i,y' j⟫_ℂ=⟪y' i,y j⟫_ℂ)
    (hp : Dense (Submodule.span ℂ (Set.range fun i=>y' i+Complex.I•y i) : Set H))
    (hm : Dense (Submodule.span ℂ (Set.range fun i=>y' i-Complex.I•y i) : Set H))
    (u v s t : H)
    (hu : ∀ i,⟪u,y' i⟫_ℂ=⟪v,y i⟫_ℂ)
    (hs : ∀ i,⟪s,y' i⟫_ℂ=⟪t,y i⟫_ℂ) :
    ⟪u,t⟫_ℂ=⟪v,s⟫_ℂ := by
  let p (i : ActualOldDWord V) := y' i+Complex.I•y i
  let m (i : ActualOldDWord V) := y' i-Complex.I•y i
  have gram (i j : ActualOldDWord V) : ⟪p i,p j⟫_ℂ=⟪m i,m j⟫_ℂ := by
    simp only [p,m,sub_eq_add_neg,←neg_smul,inner_add_left,inner_add_right,
      inner_smul_left,inner_smul_right,map_neg,Complex.conj_I]
    rw [hSym i j]
    ring
  obtain ⟨U,hU⟩ := Recon.unitaryOfGram H (ActualOldDWord V) p m hp hm gram
  have adj (a b : H) (ha : ∀ i,⟪a,y' i⟫_ℂ=⟪b,y i⟫_ℂ) :
      U (b+Complex.I•a)=b-Complex.I•a := by
    refine hm.eq_of_inner_left (𝕜:=ℂ) fun x hx=>?_
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      rw [←hU i,U.inner_map_map]
      rw [hU i]
      simp only [p,m,sub_eq_add_neg,←neg_smul,inner_add_left,inner_add_right,
        inner_smul_left,inner_smul_right,map_neg,Complex.conj_I]
      rw [ha i]
      ring
    | zero => simp
    | add x z _ _ hx hz => rw [inner_add_right,inner_add_right,hx,hz]
    | smul c x _ hx => rw [inner_smul_right,inner_smul_right,hx]
  have h := U.inner_map_map (v+Complex.I•u) (t+Complex.I•s)
  rw [adj u v hu,adj s t hs] at h
  simp only [sub_eq_add_neg,←neg_smul,inner_add_left,inner_add_right,
      inner_smul_left,inner_smul_right,map_neg,Complex.conj_I] at h
  -- h simplifies to 2*I*(⟪u,t⟫−⟪v,s⟫)=0.
  -- prefer explicit field cancellation/ring at h:
  have ht : (2:ℂ)*Complex.I*(⟪u,t⟫_ℂ-⟪v,s⟫_ℂ)=0 := by
    linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left (by positivity))
```
Final cancellation is nonzero 2*I by simp [Complex.I_ne_zero], not positivity on ℂ; replace last premise by `by exact mul_ne_zero (by norm_num) Complex.I_ne_zero`. Also check orientation of h expansion with explicit sign; if needed linear_combination −h. This candidate code is not replayed. Existing exact APIs: Recon.unitaryOfGram, Dense.eq_of_inner_left (used FieldMoves.lean), Submodule.span_induction, LinearIsometryEquiv.inner_map_map; Complex conj notation simp lemma may be `map_I` rather than conj_I. No synthetic theorem of arbitrary massless fields: actual y,y' and hp/hm are physical old D-word receiver and proved above, the two adjoint pairs supplied by actual one-old-side W identities. The final deliverable direction-independent projected mixed W is precisely HigherProjection(3).

## 4. Exact focused scalar floor-glue source draft (native analytic leaf)
Actual f is fixed by LocalGroup above, λ=±I. This candidate isolates the only complex analysis not already imported. It proves f(0)=0 directly, so no global floor-shift theorem is needed: F(0)=f(0), F(ic)=λ f(0) and F constant. Require 0<δ<c, always possible by shrinking actual per-word margin. Exact current .ilean confirms Int.floor_eq_iff, Int.floor_le, Int.lt_floor_add_one, Int.floor_add_intCast; Mathlib.Analysis.Normed.Group.Bounded.isBounded_iff_forall_norm_le' and Mathlib.Analysis.Complex.Liouville.Differentiable.apply_eq_apply_of_bounded. Tactic details source-only.
```lean
-- Imports: Mathlib.Analysis.Complex.Liouville,
-- Mathlib.Algebra.Order.Floor.Ring, Mathlib.Analysis.Normed.Group.Bounded.
open Complex Filter Set
open scoped Topology
noncomputable section

def oldQuarterStrip (c δ : ℝ) : Set ℂ := {z | -δ<z.im ∧ z.im<c+δ}
def oldQuarterExtend (c : ℝ) (λ : ℂ) (f : ℂ→ℂ) (z : ℂ) : ℂ :=
  let n : ℤ := ⌊z.im/c⌋
  λ^n * f (z-(n:ℂ)*(c:ℂ)*I)

theorem oldQuarterFloorBounds (c : ℝ) (hc : 0<c) (z : ℂ) :
    0≤(z-(⌊z.im/c⌋:ℤ)*(c:ℂ)*I).im ∧
      (z-(⌊z.im/c⌋:ℤ)*(c:ℂ)*I).im<c := by
  have h1 := Int.floor_le (z.im/c)
  have h2 := Int.lt_floor_add_one (z.im/c)
  have h3 := (le_div_iff₀ hc).mp h1
  have h4 := (div_lt_iff₀ hc).mp h2
  simp only [Complex.sub_im,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.intCast_re,
    Complex.intCast_im,mul_zero,zero_add,mul_one,add_zero]
  constructor <;> linarith

-- Neighbor branch equality: use floor n when 0≤remainder<c;
-- floor n−1 when −c<remainder<0. Exact hshift needed only in latter case.
theorem oldQuarterExtend_local (c δ : ℝ) (hc : 0<c) (hδ : 0<δ) (hδc : δ<c)
    (λ : ℂ) (hλ : λ≠0) (f : ℂ→ℂ)
    (hshift : ∀ z : ℂ, |z.im|<δ→f (z+(c:ℂ)*I)=λ*f z)
    (n : ℤ) (w : ℂ)
    (hw : -δ<w.im-(n:ℝ)*c ∧ w.im-(n:ℝ)*c<c) :
    oldQuarterExtend c λ f w = λ^n*f (w-(n:ℂ)*(c:ℂ)*I) := by
  by_cases h : 0≤w.im-(n:ℝ)*c
  · have hn : ⌊w.im/c⌋=n := Int.floor_eq_iff.mpr
      ⟨(le_div_iff₀ hc).mpr (by linarith),(div_lt_iff₀ hc).mpr (by linarith [hw.2])⟩
    simp [oldQuarterExtend,hn]
  · have hn : ⌊w.im/c⌋=n-1 := Int.floor_eq_iff.mpr
      ⟨(le_div_iff₀ hc).mpr (by push_cast; linarith [hw.1]),
       (div_lt_iff₀ hc).mpr (by push_cast; linarith)⟩
    have hsmall : |(w-(n:ℂ)*(c:ℂ)*I).im|<δ := by
      rw [abs_lt]
      simp only [Complex.sub_im,Complex.mul_im,Complex.ofReal_re,
        Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.intCast_re,
        Complex.intCast_im,mul_zero,zero_add,mul_one,add_zero]
      constructor <;> linarith [hw.1]
    have he : w-((n-1:ℤ):ℂ)*(c:ℂ)*I =
      (w-(n:ℂ)*(c:ℂ)*I)+(c:ℂ)*I := by push_cast; ring
    simp only [oldQuarterExtend,hn,he,hshift _ hsmall]
    rw [←mul_assoc,←zpow_one λ,←zpow_add₀ hλ]
    congr 2 <;> omega

-- At any z take n=floor z.im/c. By floor bounds a neighborhood
-- stays in open −δ < w.im−n*c < c, hence one local branch.
theorem oldQuarterExtend_diff (c δ : ℝ) (hc : 0<c) (hδ : 0<δ) (hδc : δ<c)
    (λ : ℂ) (hλ : λ≠0) (f : ℂ→ℂ)
    (hf : DifferentiableOn ℂ f (oldQuarterStrip c δ))
    (hshift : ∀z:ℂ,|z.im|<δ→f (z+(c:ℂ)*I)=λ*f z) :
    Differentiable ℂ (oldQuarterExtend c λ f) := by
  intro z
  let n : ℤ := ⌊z.im/c⌋
  let q : ℂ := (n:ℂ)*(c:ℂ)*I
  have hb := oldQuarterFloorBounds c hc z
  have hr : (z-q).im = z.im-(n:ℝ)*c := by simp [q,Complex.mul_im,Complex.sub_im]
  have h0 : -δ<z.im-(n:ℝ)*c ∧ z.im-(n:ℝ)*c<c := by
    change 0≤(z-q).im ∧ (z-q).im<c at hb
    rw [hr] at hb
    exact ⟨by linarith [hb.1],hb.2⟩
  have hs : IsOpen (oldQuarterStrip c δ) :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const)
  have hz : z-q∈oldQuarterStrip c δ := by
    change -δ<(z-q).im ∧ (z-q).im<c+δ
    rw [hr]; exact ⟨h0.1,by linarith [h0.2]⟩
  have hh : DifferentiableAt ℂ (fun w=>λ^n*f (w-q)) z :=
    (differentiableAt_const _).mul ((hf.differentiableAt (hs.mem_nhds hz)).comp z
      ((differentiableAt_id).sub_const q))
  have hop : IsOpen {w:ℂ | -δ<w.im-(n:ℝ)*c ∧ w.im-(n:ℝ)*c<c} :=
    (isOpen_lt continuous_const (Complex.continuous_im.sub continuous_const)).inter
      (isOpen_lt (Complex.continuous_im.sub continuous_const) continuous_const)
  refine hh.congr_of_eventuallyEq ?_
  filter_upwards [hop.mem_nhds h0] with w hw
  exact oldQuarterExtend_local c δ hc hδ hδc λ hλ f hshift n w hw

-- Bounded entire extension ⇒ f0=0. Prove at only two points, not
-- arbitrary floor periodicity.
theorem oldQuarterScalarZero (c δ : ℝ) (hc : 0<c) (hδ : 0<δ) (hδc : δ<c)
    (λ : ℂ) (hn : ‖λ‖=1) (hne : λ≠1) (f : ℂ→ℂ)
    (hf : DifferentiableOn ℂ f (oldQuarterStrip c δ))
    (hshift : ∀z:ℂ,|z.im|<δ→f (z+(c:ℂ)*I)=λ*f z)
    (M : ℝ) (hbound : ∀ z:ℂ,0≤z.im→z.im≤c→‖f z‖≤M) : f 0=0 := by
  have hλ : λ≠0 := by intro h; simpa [h] using hn
  have hd := oldQuarterExtend_diff c δ hc hδ hδc λ hλ f hf hshift
  have hb : Bornology.IsBounded (Set.range (oldQuarterExtend c λ f)) := by
    refine isBounded_iff_forall_norm_le'.mpr ⟨M,?_⟩
    rintro _ ⟨z,rfl⟩
    have h := oldQuarterFloorBounds c hc z
    simp only [oldQuarterExtend,norm_mul,norm_zpow,hn,one_zpow,one_mul]
    exact hbound _ h.1 h.2.le
  have he := hd.apply_eq_apply_of_bounded hb (0:ℂ) ((c:ℂ)*I)
  have hfloor : ⌊(((c:ℂ)*I).im)/c⌋=1 := by simp [Complex.mul_im,hc.ne']
  have h0 : oldQuarterExtend c λ f 0=f 0 := by simp [oldQuarterExtend]
  have h1 : oldQuarterExtend c λ f ((c:ℂ)*I)=λ*f 0 := by
    simp [oldQuarterExtend,hfloor]
  rw [h0,h1] at he
  have hx : (λ-1)*f 0=0 := by rw [sub_mul,one_mul,←he,sub_self]
  exact (mul_eq_zero.mp hx).resolve_left (sub_ne_zero.mpr hne)
```
The source uses exact existing names except some tactic simp lemmas may require adjustment. Important semantic detail: in local branch proof use δ<c and remainder open interval (−δ,c), not a symmetric neighborhood allowing next n+1 branch. At any z floor remainder<c strictly, so upper neighborhood exists, even if remainder0. Floor inequality and overlap are the whole gluing proof. In final Liouville use bounded range as declared; no hidden growth rate assumption. Native actual old f receipt uses current broad-old LocalGroup producer and uniform compact θ norm, no independent physical law.

## 5. Actual compact angle-reach proof, no assumed interval producer
For a broad old w define A_w in terms of ORIGINAL support points: ∀ e∈w, ∀ x∈tsupport e.2, sin t*x₂+cos t*x₃<0. Since actual rotation is a homeomorphism and profile is pulled by its inverse, support transforms exactly `tsupport (WordN.pull R.symm f)= R '' tsupport f`: one inclusion WordN.pull_supp, the converse apply WordN.pull_supp to pulled profile with R, using pull composition inverse and support ext. Thus A_w is exactly the half predicate for the actual rotated word (Disjoined already preserved). At t0∈A_w, for each nonempty compact support use IsCompact.exists_isMaxOn (already used Recon/Proof/HalfSpectrum.lean, source lines around 129) for the continuous real function sin t0*x₂+cos t0*x₃. Its maximum m_e<0. Empty support no constraint. Take η>0 smaller than all −m_e and a fixed R>0 larger than all support norms via compact boundedness and finite word. Then for t close to t0, |sin t−sin t0|+|cos t−cos t0|<η/R and every original x in support has |x₂|,|x₃|≤R. Thus rotated third coordinate differs by less than η, so A_w contains a neighborhood. This is uniform across the entire finite word, not pointwise support positivity. For a D word apply this separately to both coordinate inequalities at t=0 to keep D; for reach across [0,c] positivity from both sin,cos≥0 and at least one >0. Then extend endpoint margins just before0 and after c by the same neighborhood result.

For any open A⊂ℝ with 0∈A, define reach A={t | uIcc 0 t⊆A}. Its OrdConnected proof: if a,b in reach and a≤x≤b, split sign of x. When x≥0 and b≥x, [0,x]⊆[0,b], hence x in reach. When x≤0 and a≤x, [x,0]⊆[a,0], hence x in reach. For openness at t∈reach, take ε>0 so (t−ε,t+ε)⊆A. For any t' with |t'−t|<ε, each s∈uIcc 0 t' either already in uIcc 0 t (hence A) or lies between t and t' (hence in this neighborhood). This direct order argument covers t,t' opposite signs as well. 0∈reach by singleton. Apply to physical A_w. Thus native LocalGroup exact interval premises all have finite compact geometry source, no abstract choice of interval or assumption of orbit ordering. A typed proof can use `Set.uIcc_of_le/uIcc_of_ge` and ordinary linarith on the interval inequalities, entirely independent of QFT. The C∞ scalar premise uses actual same-W fixed compact envelopes as already pinned in §2; old lower full Euclidean covariance is independently established earlier, not derived here.

## 6. Old tangent D-density without joint spectral theorem: native HeatLaws route
Existing `review2197-current/donors/Recon/Stmt/Forms.lean HeatLaws` has exact norm, add, trans, mem and momentum clauses: for actual old PoincareRep U with SpectrumIn forwardCone, `‖U.P μ ⟨heat U κ ε v, mem ε v⟩‖≤‖v‖/ε`. Native donor HeatCalculus supplies these (actual old lower cone already separately paid). This offers a direct actual density supplier without assuming unbounded spectral E or full complex translation tube. Let y be any actual old broad positive-a word. Shorten the word by d>0 smaller than its common strict a support margin, giving y'=vector of translated-nearer-plane word; actual old word/heat identity gives y=heat(d)y'. This uses actual old broad motion or ordered-to-broad extension (old postpoint density allowed, preserve actual word). Fix tangent b a signed coordinate. Heat(d) commutes with translations (HeatLaws.trans); on smooth vectors differentiating this bounded linear operator identity gives commutation with native P_b=±U.P μ. Exact `GoT/Defs.lean PoincareRep.P` is ±I times derivative generator; all vectors after positive heat are smooth by mem. For n≥1 split d into n+1 equal positive times ε=d/(n+1), use heat-add and generator commutation, applying momentum bound at each of n factors and norm bound on remaining one. Obtain ||P_b^n y||≤((n+1)/d)^n ||y'||. More sharply n factors suffice by applying momentum successively from the right, since P_b heat(ε) bounded on arbitrary H and commutes with each positive heat via differentiation on smooth vectors; keep n+1 to avoid a boundary domain issue. Elementary ((n+1)^n)/n!≤e^(n+1) by positive n-th term in exp(n+1) series. Therefore all scalar real tangent derivatives of f(t)=〈x,U(tb)y〉 satisfy |f^(n)(t)|≤||x||||y'|| e^(n+1)n! d^-n uniformly t, from U unitary and the literal generator derivative on smooth vectors. Taylor remainder at any real t gives convergence to f on |h|<d/e (choose d/(2e) fixed). Thus f is real analytic on ℝ, or glue complex Taylor discs to strip of radius d/(2e). Since for all sufficiently large real t the actual translated compact support lies in D, orthogonality to D vectors gives f(t)=0 there. Real analytic identity theorem on connected ℝ (or iterative overlapping discs) gives f(0)=0 for every old compact half-word, hence D span dense. This is an alternate native route using only existing actual old HeatLaws, exact bounded commutation and metric analytic Taylor; no joint spectral measure API or high reconstruction. Original direct old cone spectral strip proof remains valid. Native source still requires literal broad old heat identity (transport via exact old isometry/word motion) and the fixed-order generator/Taylor proof, not a generic density hypothesis.

Domain detail for §6: start z=heat(ε)y' (smooth). Then y=heat(nε)z by add, and on smooth vectors P_b commutes with heat(ε) by differentiating the bounded identity. Therefore P_b^n y=(P_b heat(ε))^n z. Every intermediate vector is smooth (P_b maps U.smooth→U.smooth, heat maps all H→smooth). Apply the exact momentum bound to its arbitrary H input at each factor. No attempt to apply P_b directly to the unsmoothed y'.

## 7. Exact native Reach→LocalGroup receiver via already-used donor API
Found literal review2197-current/donors/Recon/Proof/PiecesExist.lean lines 45–84, reach_eq, reach_open, exists_flow. Its interval proof uses exactly Set.ordConnectedComponent, not custom order arithmetic; this can be copied with broad predicate substitution and actual compact positivity proof from §5. This focused source avoids introducing a new interval theorem. Candidate:
```lean
theorem actualOldQuarterReachLaws (o : Ops V) (w : HalfDisjoinedWord (V:=V))
    (op : IsOpen {t : ℝ | HalfDisjoined (actualOldQuarterWord o t w.val)})
    (zeroWord : actualOldQuarterWord o 0 w.val = w.val) :
    IsOpen (actualOldQuarterReach o w) ∧
      (actualOldQuarterReach o w).OrdConnected ∧ 0∈actualOldQuarterReach o w := by
  change IsOpen (Set.ordConnectedComponent {t | HalfDisjoined (actualOldQuarterWord o t w.val)} 0) ∧
    (Set.ordConnectedComponent {t | HalfDisjoined (actualOldQuarterWord o t w.val)} 0).OrdConnected ∧
      0∈Set.ordConnectedComponent {t | HalfDisjoined (actualOldQuarterWord o t w.val)} 0
  refine ⟨isOpen_iff_mem_nhds.mpr fun t ht=>?_, ?_,?_⟩
  · rw [Set.ordConnectedComponent_eq ht]
    exact Set.ordConnectedComponent_mem_nhds.mpr (op.mem_nhds (Set.ordConnectedComponent_subset ht))
  · infer_instance
  · rw [Set.self_mem_ordConnectedComponent]
    change HalfDisjoined (actualOldQuarterWord o 0 w.val)
    simpa [zeroWord] using w.2

theorem actualOldQuarterReachPos (o : Ops V) (w : HalfDisjoinedWord (V:=V))
    {t : ℝ} (ht : t∈actualOldQuarterReach o w) :
    HalfDisjoined (actualOldQuarterWord o t w.val) := ht t Set.right_mem_uIcc
```
Exact old broad Gram proof can likewise copy the donor exists_flow s+t branch after substituting actual W/actualHalfReflect. Prefer direct whole-word rotation by R_s as in §2, since no generic RigidGram requiring Ordered. Define read at rotated half endpoint by proof irrelevance and hGram to get actual Gram. If t,s etc in reach, have hu:=actualOldQuarterReachPos ... hs, hv:=... ht; let rotated words w_s,w_t. Then actualHalfReflectJoin o hu hv gives actual disjoined cross word, hOldCov s _ ... rotates from this to actualHalfReflect o w++actualOldQuarterWord o (s+t) v by exact whole-word reflection, group law and map_append. One uses old covariance only on disjoint actual words; no rotated half assumption on right. Native scalar smoothness hSmooth (§2) still actual compact derivative source, not a fake Gram primitive. The exact donor theorem invocation is now structurally identical to original exists_flow, with its ordered word index and reach predicates replaced by the literal actual broad old ones. No replay claim.
