# Actual original same-grid first rectangular carrier: literal native old smooth S, A_F/A_G, bare P and curved coarse H

Original U01 Config/Slot/Step/adjColor/spinSeam (ActualFiniteSU2OverlapU01, ActualMicroscopicRowsU01), native old U02 OccupiedProjector.wilsonSpace and FockWords. No Paper target, no hard2, no alternate measured Q. This is the physical original FIRST ordinary auxiliary transfer after measured raw word, at actual chosen cutoff depth n(k) with ratio L and old coarse side C (fine side L*C). Original Spin history74bd292… §1–2, Bands f733245…(2)–(5), Curvature c538a714…, Determinant99ccc444…(1),(3)–(7), Integrand2d7533… §1. Actual fields must be original physical raw fine V, independent repaired V*, compatible V_f clipped from V*, column-compatible Vcol clipped from RAW V, independent coarse U*. The old U01 actual gauge law and selected physical repair/held chart still need native source, not arbitrary field witness. Here concrete matrix/path definitions precisely consume those fields, no external unspecified S, P or H.

## 1. Native actual all-AP finite paths and centered smooth column

The native old U01 positive stored link x→x+μ transports field at endpoint back to start, via adjColor U(x,μ). Negative path step uses transpose of stored predecessor link. Its AP sign is spinSeam at the actual predecessor for reversed edge (±1 inverse equals itself). Thus every full signed path uses actual periodic lifts/winding, not shortest path. Color product complete 3×3 before any path subtraction or absolute; row/column supports include all physical reads. At physical n=L*C, original rooted centered coordinate root y maps to fine coordinate L*y on each axis, since physical pos=a_f(x−n/2) and coarse pos=a_c(y−C/2), a_c=L a_f. Odd L centered box offsets relative to root are (index−(L−1)/2), actual scheme-2 first auxiliary m=J_N−1 centered convolutions. For each offset tuple from (Fin m → Fin4 → Fin L), sum displacement and average 24 coordinate-order paths over the TOTAL displacement as Spin history §1. Coefficient is L^{3/2}·L^{-4m}/24, and all possible duplicate endpoints remain distinct summands. The true S maps fine→coarse, S† reverse. No hidden measured ternary tree Q replacement.

```lean
import XuGap.ActualMicroscopicRowsU01
import XuGap.OccupiedProjector
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic

noncomputable section
open scoped BigOperators Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
namespace XuGap.ActualOriginalSameGridFirst432

abbrev ColorMat := Matrix (Fin 3) (Fin 3) ℂ
abbrev Moment4 := Fin 4 → ℂ
abbrev Lift4 := Fin 4 → ℤ
abbrev Order4 := Equiv.Perm (Fin 4)

def edgeAdj {n:ℕ}[NeZero n](U:Config n)(x:Site n)(step:Step):ColorMat :=
  if step.2 then
    fun a b=>spinSeam x step.1 * (adjColor (U (x,step.1)) a b:ℂ)
  else
    let y:=retreat x step.1
    fun a b=>spinSeam y step.1 * (adjColor (U (y,step.1)) b a:ℂ)

def endPath {n:ℕ}[NeZero n] : Site n→List Step→Site n
  |x,[]=>x
  |x,e::es=>endPath (move x e) es

def pathAdj {n:ℕ}[NeZero n](U:Config n):Site n→List Step→ColorMat
  |_,[]=>1
  |x,e::es=>edgeAdj U x e * pathAdj U (move x e) es

def orderedSteps (d:Lift4)(o:Order4):List Step :=
  (List.ofFn fun j:Fin 4=>
    List.replicate (d (o j)).natAbs (o j,decide (0≤d (o j)))).flatten

def scaleFin {C:ℕ}(L:ℕ)(hL:0<L)(v:Fin C):Fin (L*C) :=
  ⟨L*v.val,Nat.mul_lt_mul_of_pos_left v.isLt hL⟩

def coarseRoot (L C:ℕ)(hL:0<L)(y:Site C):Site (L*C) :=
  (scaleFin L hL y.1,scaleFin L hL y.2.1,
   scaleFin L hL y.2.2.1,scaleFin L hL y.2.2.2)

def boxDisplacement (L m:ℕ)(d:Fin m→Fin 4→Fin L):Lift4 :=
  fun μ=>∑j:Fin m,(((d j μ).val:ℤ)-(((L-1)/2:ℕ):ℤ))

-- The expected row orientation: S y,x maps fine x to coarse y.
def actualSmoothFirstColumn (L C m:ℕ)(hL:0<L)
    [NeZero (L*C)](Vcol:Config (L*C)) : Matrix (Slot C) (Slot (L*C)) ℂ :=
  fun y x=>
    if y.2.1 = x.2.1 then
     ((((L:ℝ)^(3/2:ℝ)):ℂ)/
        ((L:ℂ)^(4*m)*(Fintype.card Order4:ℂ))) *
      ∑ d:Fin m→Fin 4→Fin L, ∑o:Order4,
        let root:=coarseRoot L C hL y.1
        let route:=orderedSteps (boxDisplacement L m d) o
        if endPath root route=x.1 then
          pathAdj Vcol root route y.2.2 x.2.2
        else 0
    else 0

abbrev PlusSlot (n:ℕ) := {i:Slot n // i.2.1.val<2}
abbrev MinusSlot (n:ℕ) := {i:Slot n // 2≤i.2.1.val}
abbrev AugTarget (n C:ℕ) := PlusSlot n ⊕ MinusSlot C

-- Exact rectangular target F_+ ⊕ G_- from Determinant(1),(3).
-- Complex wave g multiplies both S and S† analytically, not conjugated g.
def actualAF {n C:ℕ}
    (S:Matrix (Slot C) (Slot n) ℂ)(g:ℂ):
    Matrix (AugTarget n C) (Slot n) ℂ :=
  fun r i=>match r with
  |Sum.inl j=>if j.val=i then 1 else 0
  |Sum.inr j=>if 2≤i.2.1.val then g*S j.val i else 0

def actualAG {n C:ℕ}
    (S:Matrix (Slot C) (Slot n) ℂ)(g:ℂ):
    Matrix (AugTarget n C) (Slot C) ℂ :=
  fun r i=>match r with
  |Sum.inl j=>if i.2.1.val<2 then g*(star S) j.val i else 0
  |Sum.inr j=>if j.val=i then 1 else 0

-- Original native U02 exact positive Wilson occupied projector.
def actualFirstFineP {n:ℕ}[NeZero n](Vf:Config n):Op n :=
  XuGap.OriginalMeasure.Occupied.wilsonSpace Vf

end XuGap.ActualOriginalSameGridFirst432
end
```

Syntax cautions: boxDisplacement sum notation scope: intended `∑ j:Fin m, (((d j μ).val:ℤ) - (((L-1)/2:ℕ):ℤ))`, parentheses must retain center SUBTRACTED FOR EACH j, not once after sum. Write explicitly when materialized. scaleFin lemma exact argument order may need Nat.mul_lt_mul_left hL. actualSmoothFirstColumn real L power cast should write explicit `((((L:ℝ)^(3/2:ℝ):ℝ):ℂ)...)`. `Fintype.card Order4` =24, not assumed when defining; exact cardinal of perm Fin4. `star S` rectangular Mathlib star is conjugateTranspose (same native source); if typeclass star only square, use `Sᴴ` with scoped Matrix. Old actual all-AP spinSeam every μ. No native replay.

## 2. Exact first free coarse band and physical curved H (actual source formulas)

First original smooth outgoing width M=L, incoming width1, m=J_N−1. Original Spin history(1),(2): factor h_L(q_l)^m, exact graph vector `v=(1/L) Σ_l h_L^{2m} sin q_l/(ω+k)`. Use actual centered alias l:Fin4→Fin L, center all c=(L−1)/2, q_l=(p+2π(l−c))/L. Use native gammaSpin, gradingSpin. Pole at principal p=0 removed by Bands(5); define D=L²(ω(q0)+k(q0)), d=L sin q0, A=h_L(q0)^{2m}, u=nonprincipal sum; Hden=D(1+u·u)+2A d·u+A²(ω−k), f=D/Hden, V=(D u+A d)/Hden. Then P_L=½ I +½Γ[(2f−1)I+2i γ·V]. Bilinear products, no Hermitian absolute in analytic continuation. Complex sqrt positive branch on real cube and common strip, no zero denominator at principal (D=0,d=0,A=1,Hden=2). Physical p=0 P_L=P_- exactly. Use true countable Fourier coefficients of K=2P_L−I and actual averaged coordinate transport on coarse U*, same old all-AP spin signs. Define T(U*) by periodized lift (row y→y+d). For actual perturbed band H=(I+T (T²−I+I)^−1/2)/2, written binomial series at R=T²−I (operator R weighted absolute grouped defect <1/2 on cap). Value matrix equality R=T²−I; absolute path representation must use same-displacement grouped transport difference per U10 §§11–13, not sum absolute independent T² and I. This is the actual curved H, not free H at arbitrary field.

Source candidate extension (mathematical formula exact; Lean spelling unreplayed):
```lean
namespace XuGap.ActualOriginalSameGridFirst432
open MeasureTheory

def wilsonK (q:Moment4):ℂ :=
  -1+∑μ:Fin 4, (1-Complex.cos (q μ))
def omega (q:Moment4):ℂ :=
  Complex.sqrt (wilsonK q^2+∑μ:Fin 4,Complex.sin (q μ)^2)
def boxSymbol (L:ℕ)(q:Moment4):ℂ :=
  ∏μ:Fin 4, ((L:ℂ)⁻¹ * ∑j:Fin L,
    Complex.exp (Complex.I*((j.val:ℂ)-(((L-1)/2:ℕ):ℂ))*q μ))
def aliasMom (L:ℕ)(p:Moment4)(a:Fin 4→Fin L):Moment4 :=
  fun μ=>(p μ+2*(Real.pi:ℂ)*(((a μ).val:ℂ)-(((L-1)/2:ℕ):ℂ)))/(L:ℂ)

def firstBandK (L m:ℕ)(p:Moment4):Matrix (Fin 4) (Fin 4) ℂ :=
  let q : Moment4:=fun μ=>p μ/(L:ℂ)
  let d : Moment4:=fun μ=>(L:ℂ)*Complex.sin (q μ)
  let D : ℂ:=(L:ℂ)^2*(omega q+wilsonK q)
  let a : ℂ:=boxSymbol L q^(2*m)
  let u : Moment4:=fun μ=>(L:ℂ)⁻¹*
    ∑b:Fin 4→Fin L,
      if ∀ν:Fin 4,(b ν).val=(L-1)/2 then 0
      else let qb:=aliasMom L p b
           boxSymbol L qb^(2*m)*Complex.sin (qb μ)/(omega qb+wilsonK qb)
  let den:=D*(1+∑μ:Fin 4,u μ^2)+
    2*a*(∑μ:Fin 4,d μ*u μ)+a^2*(omega q-wilsonK q)
  gradingSpin * ((2*(D/den)-1) • (1:Matrix (Fin 4) (Fin 4) ℂ)+
    (2*Complex.I) • ∑μ:Fin 4, ((D*u μ+a*d μ)/den) • gammaSpin μ)

def firstBandFourier (L m:ℕ)(d:Lift4)(α β:Fin 4):ℂ :=
  ((2*(Real.pi:ℂ))⁻¹)^4 *
  ∫p in Set.pi Set.univ (fun _ : Fin 4=>Set.Icc (-Real.pi) Real.pi),
    Complex.exp (-Complex.I*∑μ:Fin 4,(d μ:ℂ)*(p μ:ℂ))*
      firstBandK L m (fun μ=>(p μ:ℂ)) α β

def firstBandTransported {C:ℕ}[NeZero C](L m:ℕ)(Us:Config C):Op C :=
  fun y x=>∑'d:Lift4, firstBandFourier L m d y.2.1 x.2.1 /
    (Fintype.card Order4:ℂ) *
    ∑o:Order4, let route:=orderedSteps d o
      if endPath y.1 route=x.1 then pathAdj Us y.1 route y.2.2 x.2.2 else 0

def actualFirstCoarseH {C:ℕ}[NeZero C](L m:ℕ)(Us:Config C):Op C :=
  let T:=firstBandTransported L m Us
  let E:=T*T-1
  (1/2:ℂ) • (1+T*(∑'j:ℕ,
    (((-1:ℂ)^j * (Nat.choose (2*j) j:ℂ))/(4:ℂ)^j) • E^j))
end XuGap.ActualOriginalSameGridFirst432
```

Source syntax guard: `boxSymbol L q^(2*m)` parses as (boxSymbol L q) ^ ..., ensure parentheses. `firstBandFourier` integration variable p type `Fin4→ℝ` explicit if inference fails. Alias centered subtraction must be in ℂ, as comment, not Nat saturating. True same-lift AP spin and color grouping before abs. Wave factor g=Complex.exp(z/2) inserted only in actualAF / actualAG. Actual projection property on cap follows original Curvature and native bare P exact `wilson_quat`; do not assert totalized tsum same projection on offcap extension. Exact first free kernel and smooth row actual Fourier/periodization proof U10 §§12–13. A countable/summed path matrix definition alone is not native proof of actual strip or row bound.

## 3. Same actual first microscopic word, exact raw-to-centered caveat

Native U02 FockWords.lean blob5ecc8fe8… originalColumn=slotX+slotY.comp charge.vecMulLinear, and original_matrix_element gives fieldWord U masslessTuning k f = I^k·fockForm(reference, actWord originalColumn ... (original U)). The bare Grassmann raw row is not identical as a KET operator to centered slotX. For the actual concrete **full separated sixteen word** cross auxiliary contacts vanish by site-local charge and disjoint profiles, and I^16=1; hence its exact physical bra reading equals the corresponding centered word via U10 earlier source. This whole-word conversion is performed before first auxiliary S, not an equality of individual bare RAW/centered ket perturbations. Original paper T_s transfers prepared centered odd mark as specified; if studying a singleton raw physical probe before this conversion, keep originalColumn's additional contact row exactly. Do not use trivial odd vacuum expectation zero to claim nonzero open-source equality. Original actual P at supported raw links comes from native OccupiedAtLinks.at_links: exists actual paired frame with wedge of wilsonSpace=original U and same reference. Changes of repair from V* to V_f via original Regions and compatible clipping explicitly retained, no unconditioned independent V* replacement.

At fixed compatible pair, actual compressed Gram and inverse are now computed from literal AF, AG, P, H (first B=1), not arbitrary matrices. Existing rectangular exact determinant/three-list local coefficient theorem binds them when supplied exact paired orientation and invertible compression; full original local rotations, scalar projected source and selected gauge conditional chart still need actual native registration. Exact physical first smooth column and H source definitions above answer earliest spin matrix producer even without uniform norm replay. The final numerical M_s still uses same actual signed regular connected log and physical local Gaussian/reference/instruction coefficient integration, not just this held matrix. No score.
## 4. Exact physical first compressed inverse and output rows, same wave

Actual source variables are as §1–3; below use the actual functions just defined, so no external S/P/H witness. The whole pair uses fine compatible V_f for P, raw-column-compatible Vcol for smooth S, and independent repaired coarse Us for H, all actual of original gauge/repair law. Fine B=1 at bare. For real wave z, g=e^{z/2}, for complex continuation replace both columns by analytic g, and continue adjoint as R(sharp z)^† with same analytic z. This is precisely original Integrand(1), Determinant(3)–(7), Curvature(4).

```lean
namespace XuGap.ActualOriginalSameGridFirst432

abbrev Domain (n C:ℕ) := Slot n ⊕ Slot C

def firstDomainProjection {n C:ℕ}(P:Op n)(H:Op C):
    Matrix (Domain n C) (Domain n C) ℂ :=
  fun i j=>match i,j with
  |Sum.inl a,Sum.inl b=>P a b
  |Sum.inr a,Sum.inr b=>(1-H) a b
  |_,_=>0

def firstAugRow {n C:ℕ}(S:Matrix (Slot C) (Slot n) ℂ)(z:ℂ):
    Matrix (AugTarget n C) (Domain n C) ℂ :=
  fun i j=>match j with
  |Sum.inl f=>actualAF S (Complex.exp (z/2)) i f
  |Sum.inr c=>actualAG S (Complex.exp (z/2)) i c

def firstAugRowSharp {n C:ℕ}(S:Matrix (Slot C) (Slot n) ℂ)(z:ℂ):
    Matrix (Domain n C) (AugTarget n C) ℂ :=
  (firstAugRow S (star z))ᴴ

def actualFirstGram {n C:ℕ}(P:Op n)(H:Op C)
    (S:Matrix (Slot C) (Slot n) ℂ)(z:ℂ):
    Matrix (AugTarget n C) (AugTarget n C) ℂ :=
  firstAugRow S z * firstDomainProjection P H * firstAugRowSharp S z

def actualFirstAugInverse {n C:ℕ}(P:Op n)(H:Op C)
    (S:Matrix (Slot C) (Slot n) ℂ)(z:ℂ):
    Matrix (Domain n C) (AugTarget n C) ℂ :=
  firstDomainProjection P H * firstAugRowSharp S z * (actualFirstGram P H S z)⁻¹

def actualFirstK {n C:ℕ}(P:Op n)(H:Op C)
    (S:Matrix (Slot C) (Slot n) ℂ)(z:ℂ):
    Matrix (Slot n) (AugTarget n C) ℂ :=
  fun i j=>actualFirstAugInverse P H S z (Sum.inl i) j

def actualFirstT {n C:ℕ}(P:Op n)(H:Op C)
    (S:Matrix (Slot C) (Slot n) ℂ)(z:ℂ):
    Matrix (Slot C) (AugTarget n C) ℂ :=
  fun i j=>actualFirstAugInverse P H S z (Sum.inr i) j

def actualFirstInternal {n C:ℕ}(P:Op n)(H:Op C)
    (S:Matrix (Slot C) (Slot n) ℂ)(z:ℂ):Op n :=
  actualFirstK P H S z * actualAF S (Complex.exp (z/2))

def actualFirstParticleEnd {n C:ℕ}(P:Op n)(H:Op C)
    (S:Matrix (Slot C) (Slot n) ℂ)(z:ℂ):
    Matrix (Slot C) (Slot n) ℂ :=
  actualFirstT P H S z * actualAF S (Complex.exp (z/2))

def actualFirstHoleEnd {n C:ℕ}(P:Op n)(H:Op C)
    (S:Matrix (Slot C) (Slot n) ℂ)(z:ℂ):
    Matrix (Slot n) (Slot C) ℂ :=
  actualFirstK P H S z * actualAG S (Complex.exp (z/2)) * H

def actualFirstOutputY {n C:ℕ}(P:Op n)(H:Op C)
    (S:Matrix (Slot C) (Slot n) ℂ)(z:ℂ):Op C :=
  -(actualFirstT P H S z * actualAG S (Complex.exp (z/2)) * H)

-- Source alias for the physical inputs at actual first chart fields.
def actualFirstPhysicalGram (L C m:ℕ)(hL:0<L)
    [NeZero (L*C)][NeZero C](Vf Vcol:Config (L*C))(Us:Config C)(z:ℂ):
    Matrix (AugTarget (L*C) C) (AugTarget (L*C) C) ℂ :=
  actualFirstGram (actualFirstFineP Vf) (actualFirstCoarseH L m Us)
   (actualSmoothFirstColumn L C m hL Vcol) z

theorem actualFirstAug_right {n C:ℕ}(P:Op n)(H:Op C)
    (S:Matrix (Slot C) (Slot n) ℂ)(z:ℂ)
    (h : actualFirstGram P H S z*(actualFirstGram P H S z)⁻¹=1) :
    firstAugRow S z*actualFirstAugInverse P H S z=1 := by
  unfold actualFirstAugInverse
  rw [←Matrix.mul_assoc,←Matrix.mul_assoc]
  exact h

theorem actualFirstAug_range {n C:ℕ}(P:Op n)(H:Op C)
    (S:Matrix (Slot C) (Slot n) ℂ)(z:ℂ)
    (h: firstDomainProjection P H * firstDomainProjection P H =
       firstDomainProjection P H):
    firstDomainProjection P H * actualFirstAugInverse P H S z =
      actualFirstAugInverse P H S z := by
  unfold actualFirstAugInverse
  rw [←Matrix.mul_assoc,←Matrix.mul_assoc,h]

end XuGap.ActualOriginalSameGridFirst432
```

Source syntax guard: actualFirstAug_right after unfolding uses associativity to regroup R((Pcal Rsharp) Z⁻¹)=((R Pcal)Rsharp) Z⁻¹, then exactly h after actualFirstGram unfolds. Similar range Pcal((Pcal Rsharp) Z⁻¹)=((Pcal Pcal)Rsharp) Z⁻¹. Need import Matrix.NonsingularInverse (if not inherited); these are exact finite matrix identities. On actual compatible cap original Curvature(4) gives Pcal orthogonal projection, actual compressed A restricted to ranPcal injective/surjective and Gram invertible; h hypotheses are specifically those physical proven premises, not assuming physical vacuum Pf invertible. The right inverse has range ranPcal by second identity, hence equals the unique original inverse A^-1 restricted domain, giving exact K,T and (6),(7). Off cap retain original entire augmented determinant, not inverse times λ=0. For continued hole row use reflected sharp on the matrix, no direct conjugation of complex wave. Native source-only.

**Rooted scalar** from this same Gram Z: choose original positive spectral enclosure via actual Curvature floor lo>0 and upper hi≥lo, center (hi+lo)/2, radius (hi−lo)/2+lo/4, so circle ζ(θ) in right halfplane and contains [lo,hi]. At each actual AugTarget row i,
  ℓ_i=(1/(4π))∫_0^{2π} log ζ(θ) · (ζ(θ)I−Z)^−1_{ii} · radius e^{iθ} dθ
is literal half-rooted log; sign flips if using (Z−ζ)^−1. Row=i fixed, not cyclic partial trace. Sum all rows once (fine+coarse−) =logλ on real compatible pair by Determinant(4) and quaternionic paired orientations, analytic continuation same fixed contour. At first graph Y from same K,T and outgoing C_{N−1} from actual stationary calculation, not arbitrary extra λ or graph per component. Take actual scalar flat value once into global u, then grouped rooted difference and coupling compensation as original.

**True first generated classical stationary graph/scalar** (Stationary original be6db9289afcec35ad04616a858153b785a437dd §1,§3–4): calibration is on PERIODIC SPIN ONLY. With actual stationary fine field V_st(U), not random raw V, evaluate Y on coherent compatible V_st and U at zero wave, incoming graph=0, using the same literal matrix formulas but periodic spin signs (all +1 on winding), periodic bare Wilson projection, periodic coarse band and periodic smooth column. No periodic physical partition function or Pf division. Its first derivative H_1 at identity is leading gauge-covariant kernel killing a gradient; use fixed rooted axial expansion of each link circulation into based plaquette and full period loop Lie coordinates, preserving winding, restore endpoint transport and perform original signed/periodic average. Project result (I−H_periodic(U))G_1(U)H_periodic(U)=C^1_periodic(U). Then compute actual unmatched second Taylor coefficient of periodic Y(U)−C^1_periodic(U) at identity (half Hessian as homogeneous degree2), kills gradient in each argument, same based curvature expansion and projection gives C^2_periodic. Thus actual stationary periodic C_{N−1} reproduces Y through degree2. Use THESE SAME numerical G^1,G^2 rows on physical all-four-AP with their actual spin transports and physical H; physical Taylor matching has the original exponentially small winding discrepancy, retained in correction. No AP-specific refit. Scalar sign: original equation [I_N(V)−logλ+logλ(0)−I_s]≤2=u_{f,s}S_cl,s^[2], with I_N=0 first. Thus root NEGATIVE log minus its negative identity constant, first derivative zero by color, rooted quadratic curvature array from actual periodic Hessian; average and extract 2m times actual unit gauge quadratic array (moment1/2), residual zero moment =I_s. This sign is opposite the positive log used in physical Integrand residual exponent. Actual stationary fine minimizer derivative and rooted curvature lift/d_f gauge identity must be registered to compute these arrays; arbitrary G_out/C_out not actual source. Local PHYSICAL scalar e^{I_s−I_N+logλ} and graph e^{Y−C_s}, word W from these same physical AP matrices, expanded by actual grouped paths before component integration with physical winding residual. Exact first held physical matrices concretely defined; actual stationary calibration and original selected chart integration still named. No score.
## 5. Explicit PERIODIC-only stationary calibration carrier versus physical AP

Original Stationary §1 expressly uses periodic spin to determine G_s,I_s,u_f coefficients, then same rows with physical AP signs and exponential winding error (Spin history all four). Do not compute a separate physical AP Taylor fit. The periodic branch is an auxiliary stationary coefficient computation, never a replacement physical regulator/integral. Exact source candidate reuses same path displacement and band symbol, differing solely in spin seam character. At first fine P use periodic Wilson with all seam signs +1, not old native wilsonSpace AP.

```lean
namespace XuGap.ActualOriginalSameGridFirst432

def edgeAdjPeriodic {n:ℕ}[NeZero n](U:Config n)(x:Site n)(e:Step):ColorMat :=
  if e.2 then fun a b=>(adjColor (U (x,e.1)) a b:ℂ)
  else let y:=retreat x e.1
       fun a b=>(adjColor (U (y,e.1)) b a:ℂ)

def pathAdjPeriodic {n:ℕ}[NeZero n](U:Config n):Site n→List Step→ColorMat
  |_,[]=>1
  |x,e::es=>edgeAdjPeriodic U x e * pathAdjPeriodic U (move x e) es

def periodicSmoothFirstColumn (L C m:ℕ)(hL:0<L)
    [NeZero (L*C)](Vcol:Config (L*C)) : Matrix (Slot C) (Slot (L*C)) ℂ :=
  fun y x=>
    if y.2.1 = x.2.1 then
     ((((L:ℝ)^(3/2:ℝ)):ℂ)/
        ((L:ℂ)^(4*m)*(Fintype.card Order4:ℂ))) *
      ∑ d:Fin m→Fin 4→Fin L, ∑o:Order4,
        let root:=coarseRoot L C hL y.1
        let route:=orderedSteps (boxDisplacement L m d) o
        if endPath root route=x.1 then
          pathAdjPeriodic Vcol root route y.2.2 x.2.2
        else 0
    else 0

def periodicShift {n:ℕ}[NeZero n](U:Config n)(μ:Fin 4):Op n :=
  fun i j=>if j.1=advance i.1 μ ∧ i.2.1=j.2.1 then
    (adjColor (U (i.1,μ)) i.2.2 j.2.2:ℂ)
    else 0

def periodicWilsonLap {n:ℕ}[NeZero n](U:Config n)(μ:Fin 4):Op n :=
  1-(1/2:ℂ) • (periodicShift U μ+star (periodicShift U μ))
def periodicWilsonDiff {n:ℕ}[NeZero n](U:Config n)(μ:Fin 4):Op n :=
  (1/2:ℂ) • (periodicShift U μ-star (periodicShift U μ))
def periodicWilsonH {n:ℕ}[NeZero n](U:Config n):Op n :=
  chir * (-1+∑μ:Fin 4,(periodicWilsonLap U μ+
    liftSpin (gammaSpin μ)*periodicWilsonDiff U μ))

def periodicFirstFineP {n:ℕ}[NeZero n](U:Config n):Op n :=
  XuGap.OriginalMeasure.Occupied.upper (polarity (periodicWilsonH U))

def periodicFirstBandTransported {C:ℕ}[NeZero C](L m:ℕ)(U:Config C):Op C :=
  fun y x=>∑'d:Lift4, firstBandFourier L m d y.2.1 x.2.1 /
    (Fintype.card Order4:ℂ) *
    ∑o:Order4, let route:=orderedSteps d o
      if endPath y.1 route=x.1 then pathAdjPeriodic U y.1 route y.2.2 x.2.2 else 0

def periodicFirstCoarseH {C:ℕ}[NeZero C](L m:ℕ)(U:Config C):Op C :=
  let T:=periodicFirstBandTransported L m U
  let E:=T*T-1
  (1/2:ℂ) • (1+T*(∑'j:ℕ,
    (((-1:ℂ)^j * (Nat.choose (2*j) j:ℂ))/(4:ℂ)^j) • E^j))

-- This is ONLY the coherent stationary periodic graph to differentiate.
-- Vst must be the actual original stationary field at U (source below).
def periodicFirstStationaryY (L C m:ℕ)(hL:0<L)
    [NeZero (L*C)][NeZero C](Vst:Config (L*C))(U:Config C):Op C :=
  actualFirstOutputY (periodicFirstFineP Vst) (periodicFirstCoarseH L m U)
    (periodicSmoothFirstColumn L C m hL Vst) 0

end XuGap.ActualOriginalSameGridFirst432
```

At identity periodic Wilson gap holds even p=0 (Wilson H, not massless physical overlap). Curvature Gram compression remains invertible on compatible weak stationary pair, periodic physical vacuum Pf may vanish and NOT inverted. Actual Vst from original stationary implicit solve is genuine missing source, hence this last function does not by itself create Vst or stationary graph C. When actual calibrated coefficients transferred to AP, sign difference only winding paths as original, keep physical scalar root error and graph residual. No replay.