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