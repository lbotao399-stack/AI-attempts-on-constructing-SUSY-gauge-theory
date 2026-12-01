# Actual Taylor extraction and paid nonlinear remainders

**Pure October Yang–Mills; source calculation, not a completed Lean replay.**

Task: `october-pure-reproduction`, Issue #112. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root/ym_proof_understanding`.
Project input: `682f6360f0271a86f725d44f710d76970e974520`.

Primary source:
`yang-mills-group/YM@b379615f559643d30b49fb2e05e1efb83d755fc8`,
`submissions/openai-20261028/submission/YM/`.
The registry compares those bytes with
`yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464`.

This unit derives the actual stationary third and fourth multilinear tensors,
their three exchange terms and prices, the successive cubic/quartic extraction,
and the paid fifth-order classical and third-order loop remainders. Every
field, color space, atom family, external wave and finite-period counting
factor is retained. The native finite-dimensional `picker` implementation is
an explicitly imported supplier; this note introduces no field projection.

## 1. Active route and exact meanings

The following are active callsites, rather than similarly named historical
interfaces.

| Input | Actual source supplier | Output |
|---|---|---|
| Actual stationary graph and its full Hessian | `Next/STATIONARY/Joint/FourPoint.lean`: `Stayed.accrue`, `Stayed.tally`, `radiant`, `triumph3`, `triumph4` | Complete third/fourth derivatives of `victory` |
| Full cubic/fourth local texts and inverse Hessian | `Next/STATIONARY/Shape/Exchange.lean`: `peakPulse3`, `peakPulse4`, `pure_beat`, `press_beat`, `pennies`, `exchangeYield` | Exact `HasRecord` at prices \(A'/6\) and \((C'+3A'(DA'))/24\) |
| Those records, full Ward/reality/color identities | `Next/STATIONARY/Lift/Ward.lean`: `withdrew`; `Lift/Pathways.lean`: `strokes`, `artery_funded` | Whole invariant, real, absolutely summable path families |
| Third-order family with its complete higher jets | `Shape/ClassicalMatch.lean`: `orbit_cost`; `UVExtension/Reward/Choices.lean`: `box_unit`, `gateReady`, `readyAssembly` | Same-family cubic subtraction before fourth-order extraction |
| Same classical and loop data | `Reward/Choices.lean`: `colorReady`; `Reward/Heal.lean`: `ceilings` | One `emitBase`, all classical jets through order four, actual `FiniteBound` |
| Uniform derivatives on the actual real ball | `PhysicalNext/RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP/Shellac/Pine.lean`: `pools`; `Proof.lean`: `unshine` | Paid fifth-order classical remainder |
| Actual determinant/loop residual and its first two derivatives | `Shellac/Turmeric.lean`: `hills`, `sputter`; `Smug.lean`: `swain` | Paid cubic loop remainder plus explicit linear/quadratic errors |
| These same payments, fixed \(L\), all admitted auxiliary periods | `Sienna/Nuts.lean`, `Shellac/Mars.lean`: `pole`; `Shellac/Sables.lean`: `erudite` | Eventually the literal \((\operatorname{betaF}G\,t\,L)^{-23/20}\) bound |

The source `Rays n f` is a qualitative real-ray condition. For the
real-valued functions used here, with `AnalyticAt ℝ f 0`,
`Infrastructure/Jets.rays_jet` proves exactly
\[
\operatorname{Rays}n\,f
\quad\Longleftrightarrow\quad
\forall i<n,\qquad
\operatorname{iteratedFDeriv}_{\mathbb R}i\,f\,0=0.
\]
Its ray constants are not a uniform remainder payment. The latter is supplied
only after the real-ball derivative estimates below.

The source's normalized complex multilinear coefficient is
\[
\operatorname{noteAt}f\,n
=(n!)^{-1}\,\operatorname{beat}f\,0\,n,
\]
where `beat` is the complex multilinear extension of the complete real
\(n\)-th derivative. Thus
\[
\operatorname{beat}f\,0\,n(\operatorname{axes}\circ v)
=
\operatorname{iteratedFDeriv}_{\mathbb R}n\,f\,0\,v.
\]

For the source variable \(t\), `Picture G t` represents the complete
\((t+1)\)-leg coefficient; `Space t` has \(t\) independent momenta, and
\[
\operatorname{plotted}p
=
\operatorname{Fin.cons}\!
\left(-\sum_{i:\operatorname{Fin}t}p\circ\operatorname{strand}i\right)
\left(i\mapsto p\circ\operatorname{strand}i\right).
\]
The dependent first momentum is always the negative sum of the others.

On a finite period \(m\), the source `glyph p i b` is the complete tuple of
Fourier waves with momentum tuple \(p\), color labels \(i\) and link-direction
labels \(b\). The source definitions are
\[
\operatorname{collected}L\,p\,i\,b
=
\begin{cases}
|\operatorname{Site}m|\,L\,i\,b(\operatorname{outphase}p),
 &\displaystyle\sum_jp\,j=0,\\
0,&\displaystyle\sum_jp\,j\ne0 ,
\end{cases}
\]
\[
\operatorname{Recorded}L\,f\,A
\quad\Longleftrightarrow\quad
\forall p\,i\,b,\qquad
\left\|
\operatorname{noteAt}f(t+1)(\operatorname{glyph}p\,i\,b)
-\operatorname{collected}L\,p\,i\,b
\right\|\le A.
\]
Here \(|\operatorname{Site}m|=(m.\mathrm{val})^4\) is the counting volume.
All momentum tuples occur, including nonconserving tuples and harmonic
momenta. An error measured per site must be multiplied by this volume in the
`Recorded` argument.

Finally,
\[
\begin{aligned}
&\operatorname{HasRecord}F\,\sigma\,A\,t\\
&\quad\Longleftrightarrow
\exists L:\operatorname{Picture}G\,t,\quad
(\forall i\,j,\operatorname{Firm}\sigma\,A(L\,i\,j))
\ \land\
(\forall k,\operatorname{Recorded}L(F\,k)\,0).
\end{aligned}
\]
`Firm σ A` means one holomorphic, reciprocal-periodic function on the full
strip \(|\operatorname{Im}p\,i|<\sigma\), with norm at most \(A\) everywhere
on that strip. The witness \(L\) is the same for every finite period in the
sequence.

Sources: `Infrastructure/Jets.lean`: `Rays`, `rays_jet`, `Firm`, `noteAt`;
`Lift/ManyLegs.lean`: `plotted`; `Lift/Pathways.lean`: `glyph`, `collected`,
`Recorded`; `Shape/ClassicalMatch.lean`: `HasRecord`.

## 2. Stationary differentiation: every third and fourth term

This section uses the source's generic variables
\(F:X\times Y\to\mathbb R\) and \(S:X\to Y\). It does not change the
physical variables later substituted into them.

The source `Stayed F S` requires
\[
F\text{ analytic at }0,\qquad
S0=0,\qquad S\text{ analytic at }0,
\]
\[
\forall v\text{ sufficiently near }0,\qquad
\operatorname{fderiv}_{\mathbb R}
(y\mapsto F(v,y))(Sv)=0 .
\]
The native definitions are
\[
\operatorname{viewS}S\,x=(x,Sx),
\]
\[
\operatorname{fieldT}S\,a
=\operatorname{fderiv}_{\mathbb R}(\operatorname{viewS}S)0\,a,
\]
\[
\operatorname{fieldU}S\,a\,b
=\operatorname{iteratedFDeriv}_{\mathbb R}2
(\operatorname{viewS}S)0[a,b].
\]

### 2.1 The stationary identities that remove higher graph derivatives

For every \(y\in Y\), differentiating the actual stationary equation gives
\[
\operatorname{fderiv}_{\mathbb R}F(\operatorname{viewS}S\,v)(0,y)=0
\]
near zero, and hence
\[
\operatorname{iteratedFDeriv}_{\mathbb R}2F0
[\operatorname{fieldT}S\,a,(0,y)]=0.
\tag{2.1}
\]
Because the first entry of `viewS` is the identity,
\[
(\operatorname{fieldT}S\,a).1=a,
\qquad
\operatorname{fieldU}S\,a\,b
=(0,(\operatorname{fieldU}S\,a\,b).2),
\]
\[
\left(
\operatorname{iteratedFDeriv}_{\mathbb R}3
(\operatorname{viewS}S)0[a,b,c]
\right).1=0.
\tag{2.2}
\]
Differentiating the stationary equation twice yields the complete identity
\[
\begin{aligned}
&\operatorname{iteratedFDeriv}_{\mathbb R}3F0
[(0,y),\operatorname{fieldT}S\,a,\operatorname{fieldT}S\,b]\\
&\qquad=
-\operatorname{iteratedFDeriv}_{\mathbb R}2F0
[\operatorname{fieldU}S\,a\,b,(0,y)].
\end{aligned}
\tag{2.3}
\]
These are `Stayed.margin`, `hedge`, `lower`, `under` and `reserve`.

The source `D a f` is the function \(x\mapsto\operatorname{fderiv}_{\mathbb R}f\,x\,a\).
The first derivative of the stationary action also has the germ identity
\[
D_a(F\circ\operatorname{viewS}S)
=
D_{\operatorname{fieldT}S\,a}F\circ\operatorname{viewS}S,
\tag{2.4}
\]
where the source operator \(D_a f\) is the directional derivative
\(x\mapsto\operatorname{fderiv}_{\mathbb R}f\,x\,a\).
For (2.4), the difference between the actual tangent at \(v\) and the fixed
tangent at zero has first entry zero, so the stationary equation annihilates
that difference. The tangent at \(v\) has not been replaced in the field.

### 2.2 Complete third derivative

Apply the second derivative chain rule to the right side of (2.4).
Its term containing `fieldU` is
\[
\operatorname{iteratedFDeriv}_{\mathbb R}2F0
[\operatorname{fieldU}S\,b\,c,\operatorname{fieldT}S\,a]=0
\]
by (2.1), (2.2) and Hessian symmetry. Therefore `Stayed.accrue` gives,
for every \(a,b,c\in X\),
\[
\boxed{
\begin{aligned}
&\operatorname{iteratedFDeriv}_{\mathbb R}3
(F\circ\operatorname{viewS}S)0[a,b,c]\\
&\quad=
\operatorname{iteratedFDeriv}_{\mathbb R}3F0
[\operatorname{fieldT}S\,a,
 \operatorname{fieldT}S\,b,
 \operatorname{fieldT}S\,c].
\end{aligned}}
\tag{2.5}
\]

### 2.3 Complete fourth derivative

The source `combine3` applies the third derivative chain rule to
\(D_{\operatorname{fieldT}S\,a}F\circ\operatorname{viewS}S\).
There are one fourth-derivative term, three terms containing the second
graph derivative, and one term containing the third graph derivative.
The last is
\[
\operatorname{iteratedFDeriv}_{\mathbb R}2F0
\left[
\operatorname{iteratedFDeriv}_{\mathbb R}3
(\operatorname{viewS}S)0[b,c,d],
\operatorname{fieldT}S\,a
\right]=0
\]
by (2.1) and (2.2). The three remaining terms are all present:
\[
\boxed{
\begin{aligned}
&\operatorname{iteratedFDeriv}_{\mathbb R}4
(F\circ\operatorname{viewS}S)0[a,b,c,d]\\
={}&
\operatorname{iteratedFDeriv}_{\mathbb R}4F0
[\operatorname{fieldT}S\,a,\operatorname{fieldT}S\,b,
 \operatorname{fieldT}S\,c,\operatorname{fieldT}S\,d]\\
&+
\operatorname{iteratedFDeriv}_{\mathbb R}3F0
[\operatorname{fieldU}S\,c\,d,\operatorname{fieldT}S\,a,
 \operatorname{fieldT}S\,b]\\
&+
\operatorname{iteratedFDeriv}_{\mathbb R}3F0
[\operatorname{fieldU}S\,b\,c,\operatorname{fieldT}S\,a,
 \operatorname{fieldT}S\,d]\\
&+
\operatorname{iteratedFDeriv}_{\mathbb R}3F0
[\operatorname{fieldU}S\,b\,d,\operatorname{fieldT}S\,a,
 \operatorname{fieldT}S\,c].
\end{aligned}}
\tag{2.6}
\]
No factor \(3\) has replaced these three different pairings. The factor \(3\)
appears only later when their three absolute bounds are added.

Source: `Next/STATIONARY/Joint/FourPoint.lean`:
`combine3` and the complete `Stayed` namespace proof bodies.

## 3. The full inverse Hessian gives all three negative exchange terms

### 3.1 The exact matrix identity

The source `radiant` uses the full matrices
\(N,H,L,D\), with
\[
N=H+L^{\mathsf T}L,\qquad
HD=0,\qquad H^{\mathsf T}=H,\qquad
\det N\ne0,\qquad\det(LD)\ne0 .
\tag{3.1}
\]
All dimensions are those declared in the source:
\(N,H\) are square on the whole finite-dimensional space;
\(L\) and \(D\) have opposite rectangular shapes.

First,
\[
D^{\mathsf T}H=(HD)^{\mathsf T}=0.
\]
Then
\[
\begin{aligned}
(LD)^{\mathsf T}LN^{-1}H
&=D^{\mathsf T}L^{\mathsf T}LN^{-1}H\\
&=D^{\mathsf T}(N-H)N^{-1}H\\
&=D^{\mathsf T}H-D^{\mathsf T}HN^{-1}H\\
&=0.
\end{aligned}
\]
The actual square matrix \(LD\) is invertible, so
\[
LN^{-1}H=0,
\]
and consequently
\[
HN^{-1}H
=(N-L^{\mathsf T}L)N^{-1}H
=H.
\tag{3.2}
\]
For all full vectors \(u,v\),
\[
\boxed{
\operatorname{dotProduct}(H u)v
=
\operatorname{dotProduct}(H u)(N^{-1}Hv).
}
\tag{3.3}
\]
Indeed the right side is
\(u^{\mathsf T}H^{\mathsf T}N^{-1}Hv
=u^{\mathsf T}Hv\), by (3.2).
This uses the full inverse \(N^{-1}\). No physical direction or color space
has been removed.

### 3.2 Actual source matrices and stationary graph

For `StepData S`, choice \(t\), `Clip p` and complete `PathData R`,
the source defines
\[
\begin{aligned}
\operatorname{commonM}S\,t\,p\,R\,\mu
&=\operatorname{medals}S\,t\,p\,R\,\mu
  (\operatorname{fedora}S\,t)\,1\,1,\\
\operatorname{postroom}S\,t\,\mu
&=\operatorname{cannonade}S\,t\,\mu
  (\operatorname{fedora}S\,t)\,1,\\
\operatorname{postmark}S\,t\,p\,R
&=\operatorname{damage}(\operatorname{helmets}G\,c\,f)
  (x\mapsto\operatorname{merit}S\,t\,p\,R(0,x))0 .
\end{aligned}
\]
`leaflet` proves
\[
\operatorname{commonM}S\,t\,p\,R\,\mu
=
\operatorname{postmark}S\,t\,p\,R
+
(\operatorname{postroom}S\,t\,\mu)^{\mathsf T}
 \operatorname{postroom}S\,t\,\mu.
\tag{3.4}
\]
Under `Critical F p R ρ`, `R.Bounds p σ A Λ`,
`S.patch.Branches S.kernel G` and \(\mu>0\), `public_venue` supplies
a full matrix \(P\) satisfying
\[
(\operatorname{postmark}S\,t\,p\,R)\,P=0,
\quad
(\operatorname{postmark}S\,t\,p\,R)^{\mathsf T}
=\operatorname{postmark}S\,t\,p\,R,
\]
\[
\det\bigl((\operatorname{postroom}S\,t\,\mu)\,P\bigr)\ne0.
\]
The proof transports the actual gauge-orbit matrix by the invertible
`shear`, whose determinant is one. The required nonzero determinant of
`commonM` is supplied by `moment_track` using the additional actual
`PriceGap F p R η` and \(\eta>0\).
The construction of the gauge-orbit identities and `moment_track` is an
imported analytic/geometric supplier here; their exact use in (3.1)–(3.3)
has been read.

`mural` instantiates `Stayed` with
\[
\operatorname{merit}S\,t\,p\,R,
\qquad
\operatorname{soldier}F\,K\,t\,\rho .
\]
`Guessed F K ρ` gives
\[
\operatorname{fieldT}(\operatorname{soldier}F\,K\,t\,\rho)\,x
=\operatorname{saluteLe}K\,x.
\]
The actual stationary action agrees as a germ with
\[
\operatorname{victory}F\,t\,p\,R\,\rho .
\]

The source `fragment S t p R K x y` is the entire covector obtained by
putting one arbitrary vertical argument and the two full tangents
`saluteLe K x` and `saluteLe K y` into the third derivative of `merit`.
The counting duality `cash` and `helmets` is retained. In the source's local
bindings \(U=\operatorname{soldier}F\,K\,t\,\rho\),
\(B=\operatorname{helmets}G\,c\,f\),
\(C=\operatorname{postmark}S\,t\,p\,R\) and
\(V\,x\,y=(\operatorname{fieldU}U\,x\,y).2\), equation (2.3) gives the
full-vector equality
\[
\operatorname{fragment}S\,t\,p\,R\,K\,x\,y
=-C\,\operatorname{cash}B(V\,x\,y).
\tag{3.5}
\]
Equation (3.3) then replaces each complete third-derivative contraction in
(2.6) by the negative of the source's full exchange pairing
\[
\begin{aligned}
&\operatorname{amount}S\,t\,p\,R\,\mu\,K\,x\,y\,z\,w\\
&\quad=
\operatorname{dotProduct}
\bigl(\operatorname{fragment}S\,t\,p\,R\,K\,x\,y\bigr)
\left[
(\operatorname{commonM}S\,t\,p\,R\,\mu)^{-1}
\operatorname{fragment}S\,t\,p\,R\,K\,z\,w
\right].
\end{aligned}
\tag{3.6}
\]
The two negative signs in (3.5) cancel inside `amount`. The remaining negative
sign comes from the twice-differentiated stationary equation (2.3).

### 3.3 The actual complete tensors

For every \(x,y,z\), `triumph3` is
\[
\begin{aligned}
&\operatorname{iteratedFDeriv}_{\mathbb R}3
(\operatorname{victory}F\,t\,p\,R\,\rho)0[x,y,z]\\
&\quad=
\operatorname{iteratedFDeriv}_{\mathbb R}3
(\operatorname{merit}S\,t\,p\,R)0
[\operatorname{saluteLe}K\,x,
 \operatorname{saluteLe}K\,y,
 \operatorname{saluteLe}K\,z].
\end{aligned}
\tag{3.7}
\]

For every \(a,b,c',d\), `triumph4` is
\[
\boxed{
\begin{aligned}
&\operatorname{iteratedFDeriv}_{\mathbb R}4
(\operatorname{victory}F\,t\,p\,R\,\rho)0[a,b,c',d]\\
={}&
\operatorname{iteratedFDeriv}_{\mathbb R}4
(\operatorname{merit}S\,t\,p\,R)0
[\operatorname{saluteLe}K\,a,\operatorname{saluteLe}K\,b,
 \operatorname{saluteLe}K\,c',\operatorname{saluteLe}K\,d]\\
&-\operatorname{amount}S\,t\,p\,R\,\mu\,K\,a\,b\,c'\,d\\
&-\operatorname{amount}S\,t\,p\,R\,\mu\,K\,a\,d\,b\,c'\\
&-\operatorname{amount}S\,t\,p\,R\,\mu\,K\,a\,c'\,b\,d .
\end{aligned}}
\tag{3.8}
\]
All statements hold on the actual finite coarse and fine periods. Their
algebra does not assert period-independent norm bounds; those are paid next.

Sources: `Next/STATIONARY/Joint/FourPoint.lean`:
`radiant`, `commonM`, `postroom`, `postmark`, `leaflet`, `fragment`,
`amount`, `public_venue`, `mural`, `verge`, `triumph3`, `triumph4`.


## 4. Full Fourier tensors, exact factorials, and exchange prices

The source `TextS n P G` is a momentum-dependent complex multilinear form on
the whole `Atrium G P`. `Skimming S U F` identifies its complete finite-period
Fourier read with the derivative of the same real function \(F\). The source
`Pungent` supplies holomorphic dependence and reciprocal-periodicity;
`Laureate U Φ σ C` supplies both its complete tangent evaluation bound and
the bound with one arbitrary vertical argument measured in the full slab
norm.

The source `celestial Φ` is the complete complexified linear stationary
tangent. `celestial_scene` relates it to `ascentX S W`. No replacement
background or independently chosen tangent is used.

### 4.1 The full inverse contraction

Here the source has \(p:\operatorname{Fin}4\to\operatorname{Momentum}\)
and \(v:\operatorname{Fin}4\to\operatorname{Loc}G\,1\).
The price below is uniform over every complete four-leg label tuple.
In the source variables \(\Phi,V,Q,p,v\),
\[
\begin{aligned}
&\operatorname{quake}\Phi\,V\,Q\,p\,v\\
={}&
\operatorname{dotProduct}
\left(
\operatorname{vergeP}Q\,\Phi(p0)(p1)(v0)(v1)
\right)\\
&\quad\left[
(V(p2+p3))^{-1}
\operatorname{vergeP}Q\,\Phi(p2)(p3)(v2)(v3)
\right].
\end{aligned}
\tag{4.1}
\]
`vergeP` is the entire vertical covector obtained by inserting the two
`celestial` tangents into the third multilinear text. Its definition retains
the whole `ParcelG G P.L` argument of that covector.

`forecast` assumes
\[
\operatorname{Laureate}Q\,\Phi\,\sigma\,C,\qquad
\operatorname{Freezer}
((\operatorname{slabW}G\,P.L).\operatorname{dual})
(\operatorname{slabW}G\,P.L)V\,\sigma\,D,\qquad D\ge0,
\]
\[
\forall i,\quad p\,i\in\operatorname{strip}\sigma,\qquad
p0+p1+p2+p3=0,\qquad p0+p1\in\operatorname{strip}\sigma.
\]
The source's weighted full-vector duality is
\[
\|\operatorname{dotProduct}v\,w\|
\le
X.\operatorname{dual.rate}(-p)v\;
X.\operatorname{rate}p\,w .
\]
Using \(p0+p1=-(p2+p3)\), the two complete factors are bounded respectively by
\(C\) and \(DC\). Hence
\[
\boxed{\|\operatorname{quake}\Phi\,V\,Q\,p\,v\|\le C(DC).}
\tag{4.2}
\]
There is no factor counting the number of vertical basis elements: the
source `verge_fee` uses the dual norm against all unit vectors and
`Freezer` supplies an operator bound for the full inverse.

### 4.2 Strip widths and all three pairings

The source
\[
\operatorname{surfHeight}t\,\sigma
=\frac{\sigma}{2(t+1)}
\]
ensures that every `plotted` momentum lies in
\(\operatorname{strip}(\sigma/2)\) and every sum of two such momenta lies in
\(\operatorname{strip}\sigma\). In particular,
\[
\operatorname{surfHeight}2\,\sigma=\frac{\sigma}{6},
\qquad
\operatorname{surfHeight}3\,\sigma=\frac{\sigma}{8}.
\tag{4.3}
\]

The complete definitions are
\[
\operatorname{pureStroke}\Phi\,Y
=\frac1{3!}\operatorname{squadron}\Phi\,Y,
\tag{4.4}
\]
\[
\begin{aligned}
\operatorname{pressStroke}\Phi\,Y\,L\,V
=\frac1{4!}\bigl(
&\operatorname{squadron}\Phi\,L
-\operatorname{quaver}\Phi\,V\,Y(\operatorname{Equiv.refl})\\
&-\operatorname{quaver}\Phi\,V\,Y\,\operatorname{quadrant}\\
&-\operatorname{quaver}\Phi\,V\,Y(\operatorname{Equiv.swap}1\,2)
\bigr).
\end{aligned}
\tag{4.5}
\]
Here `quadrant` sends the argument order to \([0,3,1,2]\).
The other two orders are \([0,1,2,3]\) and \([0,2,1,3]\).
Each `quaver` is (4.1) on its indicated full momentum and tangent tuple.

`peakPulse3` and `peakPulse4` extend (3.7) and (3.8) as equalities of full
complex multilinear forms. The latter is the exact sum of the three
`fieldPulse` terms, with the full inverse `commonM`. `full_tex` and
`quavSpike` then read these forms on every finite-period tuple. They retain
the counting factor \(|\operatorname{Site}c|\), both in the momentum-conserving
case and in the exact zero for the nonconserving case.

Consequently `pure_beat` and `press_beat` prove
\[
\operatorname{Recorded}
(\operatorname{pureStroke}\Phi\,Y)
(\operatorname{victory}F\,t\,p\,R\,\rho)0,
\tag{4.6}
\]
\[
\operatorname{Recorded}
(\operatorname{pressStroke}\Phi\,Y\,T\,V)
(\operatorname{victory}F\,t\,p\,R\,\rho)0.
\tag{4.7}
\]
The second uses the actual `shaftInv` receipt:
the finite-period inverse of the same `commonM` is read from \(V^{-1}\).
It is not inferred merely from positivity of some other covariance.

### 4.3 Numerical prices

Assume \(\sigma>0\) and all of the actual analytic inputs
\[
\operatorname{Fresh}(\operatorname{celestial}\Phi)\,\sigma,\quad
\operatorname{Pungent}U\,\sigma,\quad
\operatorname{Pungent}T\,\sigma,\quad
\operatorname{Poster}\sigma\,V,
\]
\[
\operatorname{Laureate}U\,\Phi\,\sigma\,C,\qquad
\operatorname{Laureate}T\,\Phi\,\sigma\,D,
\]
\[
\operatorname{Freezer}
((\operatorname{slabW}G\,P.L).\operatorname{dual})
(\operatorname{slabW}G\,P.L)V\,\sigma\,E,\qquad E\ge0.
\]
`pennies` gives
\[
\forall i\,j,\quad
\operatorname{Firm}\frac{\sigma}{6}\frac C6
(\operatorname{pureStroke}\Phi\,U\,i\,j),
\tag{4.8}
\]
\[
\forall i\,j,\quad
\operatorname{Firm}\frac{\sigma}{8}
\frac{D+3C(EC)}{24}
(\operatorname{pressStroke}\Phi\,U\,T\,V\,i\,j).
\tag{4.9}
\]
The denominators are exactly \(3!=6\), \(4!=24\).
The factor \(3\) is exactly
\[
C(EC)+C(EC)+C(EC)=3C(EC),
\]
the price of all three exchange pairings.

In `exchangeYield` the local letters are \(A',C',D\). Its conclusion is
\[
\operatorname{HasRecord}
\left(i\mapsto
 \operatorname{victory}(X.\operatorname{tree}i)(Q.\operatorname{tags}i)
 p\,R(X.\operatorname{graph}i)\right)
\frac{\sigma}{6}\frac{A'}6\,2,
\tag{4.10}
\]
\[
\operatorname{HasRecord}
\left(i\mapsto
 \operatorname{victory}(X.\operatorname{tree}i)(Q.\operatorname{tags}i)
 p\,R(X.\operatorname{graph}i)\right)
\frac{\sigma}{8}
\frac{C'+3A'(DA')}{24}\,3.
\tag{4.11}
\]
The hypotheses are the actual `TicketPost Q η B T`, \(\eta>0\),
`R.Bounds p τ A C`, `P.Branches K G`,
\(\sigma>0\), `Fresh (celestial Φ) σ`, the same `Premise` for every period,
the full `Pungent` and `Laureate`
receipts for \(U,V\), a `Poster` and `GrantF` for the same medal matrix,
and `Skimming` for those same two texts on every finite period.
No limit has been substituted for these finite-period derivatives.

Sources: `Shape/Exchange.lean`: `forecast_via`, `verge_fee`, `forecast`,
`quaverFee`, `surfHeight`, `pureStroke`, `pressStroke`, `pure_beat`,
`press_beat`, `shaftPorts`, `pennies`, `exchangeYield`.

## 5. Where those prices are chosen before the block side

`Shape/VertexWeights.setWest` first fixes
\[
G,\ w,\eta,Q,Z,D,\varepsilon,\ J,\ K,
\]
with \(w>0\), \(0<\eta\le1\), \(Z\ge0\), \(Q\ge0\).
It chooses \(a,b\ge0\) **before** the incoming path width \(\sigma\) and
path budget \(A\). For every \(\sigma>0,A\ge0\), it then chooses
\[
\sigma'>0,\qquad \ell\ge0,\qquad r\ge0
\]
before the actual sequences of periods, path \(R\), loop budget \(\Lambda\),
bed, patch or block side.

The complete source requirements on those later objects include
\[
p.\operatorname{direct}\le Z,\quad R.\operatorname{Bounds}p\,\sigma\,A\,\Lambda,
\quad \operatorname{Attached}B\,R,\quad B.\operatorname{metric.strip}w\,Q,
\]
\[
\forall i:\operatorname{Side},\
\operatorname{Floor}B\,p\,i\,\varepsilon\,Q,\qquad
\forall i:\mathbb N,\
\operatorname{Bid.Sworn}B(n\,i)G,
\qquad (n\,i).\operatorname{val}\longrightarrow\infty,
\]
\[
P.J=J,\quad P.\operatorname{Branches}K\,G,\quad
\operatorname{inch}P.L\,\eta\le\sigma',\quad
\operatorname{Cruise}\Phi\,2\,\eta\,D.
\]
The output consists of full texts \(T:\operatorname{TextS}3\,P\,G\) and
\(U:\operatorname{TextS}4\,P\,G\), both `Pungent` at \(\eta\), with
\[
\operatorname{Laureate}T\,\Phi\,\eta
 (a+\operatorname{inch}P.L\,\ell),
\]
\[
\operatorname{Laureate}U\,\Phi\,\eta
 (b+\operatorname{inch}P.L\,r),
\tag{5.1}
\]
and exact `Skimming` identities for the actual `centR` at every period.

The source chooses \(a,b\) from `whiteWilson`, the two `voile` quotes for
orders \(3,4\), and the local constraint text:
\[
a=
\left|
\operatorname{giftBay}G\,2(\operatorname{Ports}2\,1)
D\,\eta(BM_\tau)
+
\operatorname{napTax}G\,J\,2\,K.\operatorname{penalty}\,D
\right|,
\]
\[
b=
\left|
\operatorname{giftBay}G\,3(\operatorname{Ports}3\,0)
D\,\eta(BN)
+
\operatorname{napTax}G\,J\,3\,K.\operatorname{penalty}\,D
\right|.
\tag{5.2}
\]
These \(B,M_\tau,N\) are exactly `setWest`'s local witnesses.
The later `greyson` and `voile` quotes supply its \(\ell,r,\sigma'\).
Their analytic constructions are retained boundaries; their order of
quantification and their actual assembly in `setWest` have been read.

The active `Reward/Heal.ceilings` uses (5.1) after `age_control` has made
the two \(\operatorname{inch}P.L\) payments at most \(1\).
Its local letters for the resulting source prices are \(a,c,E,b,w_0\).
It sets
\[
\begin{aligned}
t=\min\Bigl(
 &\min(\operatorname{surfHeight}2\,b,\operatorname{surfHeight}3\,b),\\
 &\min(\operatorname{surfHeight}1\,w_0,b/2/2)
 \Bigr),
\end{aligned}
\tag{5.3}
\]
\[
M=
1+\frac{a+1}{6}
+\frac{(c+1)+3(a+1)(E(a+1))}{24}.
\tag{5.4}
\]
Since \(a,c,E\ge0\),
\[
1\le M,\qquad
\frac{a+1}{6}\le M,\qquad
\frac{(c+1)+3(a+1)(E(a+1))}{24}\le M.
\tag{5.5}
\]
Thus both actual records are weakened to the **same** width \(t\) and
budget \(M\) before `colorReady` is used.

This is the concrete producer of the two `HasRecord` hypotheses. The
third/fourth record is not a new assumption appended to a path chosen after
the prices.

Sources: `Shape/VertexWeights.lean`: `ageGlimpse`, `setWest`;
`UVExtension/Reward/Heal.lean`: `ceilings`.
The independent one-loop supplier note records the accompanying complete
`age_control` and loop-price scheduling.

## 6. Exact records become one real invariant path family

### 6.1 Ward, reality and color identities on the same symbol

`withdrew` fixes one `Picture G t` with a strip bound, a sequence
\(m:\mathbb N\to\operatorname{Side}\) whose side tends to infinity, and
real functions \(F\,i\) on the actual periods. Its hypotheses are
\[
\operatorname{Recorded}f(F\,i)
 \bigl(\operatorname{cents}(m\,i)\,\varepsilon i\bigr),\qquad
\varepsilon i\longrightarrow0,
\]
analyticity, the complete constant-color symmetry `Stained`, the actual
gauge germ `force`, and vanishing positive derivatives below \(t+1\).

`harvest` divides by exactly \(\operatorname{cents}(m\,i)\).
For every conserving approximating mesh tuple,
\[
\left\|
\operatorname{standing}m\,F\,p\,x\,b\,i-f\,x\,b(u\,i)
\right\|\le\varepsilon i.
\tag{6.1}
\]
The same \(f\) therefore inherits the full Ward contractions, reality and
constant-color invariance. `fleet` approximates every real momentum tuple
by actual conserving finite-period tuples, modulo reciprocal periods.

In the present `box_unit` call \(\varepsilon i=0\) for every \(i\), so
(6.1) is an exact identity before taking the mesh limit.
The limit is used to obtain the identities on the entire real momentum
domain, with all color arguments retained.

### 6.2 All-leg lift and the finite-dimensional imported supplier

For \(t\ge2\), `allleg` supplies
\[
\eta>0,\quad \eta\le\sigma,\quad K\ge0
\]
before \(A\ge0\) and before the whole coefficient \(f\).
Its conclusion is a full curvature coefficient with
\[
\operatorname{fromCurl}
(\operatorname{plotted}(\operatorname{axes}p))
\bigl(a\mapsto g\,a(\operatorname{axes}p)\bigr)
=f(\operatorname{axes}p)
\]
for every real \(p\), with `Firm η (A*K)` bounds.
Its proof first applies `dimensionShift t 0`, then `independent t`.
The dimension condition is
\[
1+2t>4,
\]
which holds for \(t=2,3\). The complete homotopy construction inside
`dimensionShift` and `wall_lift` is not expanded in this unit.

`strokes` subsequently supplies a real `Skin G t` with per-placement
invariance. If the `allleg` witnesses are \(w,C\), the exact source witnesses
are
\[
\eta=\frac w2,
\]
\[
K=
C\left[
\operatorname{actualRate}w\,t\;
\operatorname{reserve}(\operatorname{picker}G(t+1))
\right],
\]
\[
\operatorname{actualRate}w\,t
=
\left(
 2\,\frac{1+w/4}{w/4}
\right)^{|\operatorname{Keys}t|}
=
\left(
 2\,\frac{1+w/4}{w/4}
\right)^{4t}.
\tag{6.2}
\]
The Laurent reality identity used before that native finite-dimensional
supplier is exactly
\[
\operatorname{readable}
\left(x\mapsto(\operatorname{market}g\,0\,x).\operatorname{re}\right)p
=
\frac{g(p)+\overline{g(-p)}}2
\tag{6.3}
\]
on the real momentum domain. `real_rescue` proves that applying `fromCurl`
to this real read still gives the same full \(f\).

The source `picker` implementation is retained as an imported
finite-dimensional supplier. Its use is restricted by the source identity
`ink_retain`:
\[
\operatorname{approached}(\operatorname{picker}G(t+1))\,f=f
\quad\text{for the entire physical invariant color tensor}.
\tag{6.4}
\]
No projected field, selected color component, or new reduced state space is
introduced here. Equations (6.3)–(6.4) explain why the actual full tensor
read is unchanged; the proof of the native finite-dimensional selection
implementation is not reproduced.

### 6.3 Every placement and every leg is paid

`carrierPath t` is a bijection
\[
\mathbb N
\simeq
\operatorname{CurRun}(t+1)\times\operatorname{Shift}(\operatorname{Keys}t).
\]
`issue P` enumerates **all** of these placements. The actual path atom
satisfies
\[
(\operatorname{artery}P\,q).\operatorname{length}
=
\operatorname{size}q.2+4(t+1).
\tag{6.5}
\]
The four plaquette edges are charged on every leg. `realpath_price` and
`artery_funded` give
\[
\begin{aligned}
&\sum_{k=0}^{\infty}
  (\operatorname{issue}P\,k).\operatorname{budget}\sigma\\
&\quad\le
A\;|\operatorname{CurRun}(t+1)|\;
|\operatorname{Ink}G(t+1)|\;
\exp\!\bigl(4\sigma(t+1)\bigr)
=A\;\operatorname{inkCost}G\,t\,\sigma .
\end{aligned}
\tag{6.6}
\]
`SumBudget` includes nonnegativity and summability, in addition to this sum
bound. `AtomWall f σ A` adds invariance of every individual atom.

`colors_align` then performs two actual finite averages: the complete
\((t+1)!\) permutation average from the multilinear Taylor coefficient,
and the complete signed-orientation average in `turnSeries`. Its
`mean_budget` divides by exactly the number of summands. Thus a record
error \(\varepsilon\) stays \(\varepsilon\), rather than being multiplied
by either count. At \(\varepsilon=0\), `aperture_eq` identifies the entire
\((t+1)\)-linear derivative using `relay_ext` and `from_note`.

Sources: `Lift/Ward.lean`: `fleet`, `harvest`, `withdrew`, `mean_budget`,
`colors_align`, `aperture_eq`; `Lift/ManyLegs.lean`: `allleg`,
`dimensionShift`, `independent`; `Lift/Pathways.lean`: `real_rescue`,
`insertPaint`, `strokes`, `ink_retain`, `artery_length`, `realpath_price`,
`artery_funded`.


## 7. Pricing the complete cubic activity's fourth derivative

The next extraction uses the fourth derivative of the **entire nonlinear**
cubic path activity. Its leading cubic derivative alone would not supply
this price.

### 7.1 The local complex radius and exact derivative cost

`Shape/ClassicalMatch.term_vault` chooses one radius \(R>0\), depending on
\(G,\sigma>0\), before the atom degree, the complete atom, the period and
the placement. On that radius, each unmasked atom has a holomorphic
extension bounded by
\[
b.\operatorname{budget}\sigma\,
|\operatorname{slotConst}G|^n .
\tag{7.1}
\]
This radius concerns the atom's actual matrix-exponential coordinates. It
is not the radius of the nonlinear stationary graph.

`LocalOracle.outline` uses the source recurrence
\[
\operatorname{circleTax}R\,0=1,\qquad
\operatorname{circleTax}R(n+1)
=\frac{\operatorname{circleTax}R\,n}{R/2^{n+1}},
\]
and proves, on the ball of radius \(R/2^n\),
\[
\|\operatorname{iteratedFDeriv}_{\mathbb C}n\,f\,y\|
\le A\,\operatorname{circleTax}R\,n .
\]
Iterating that recurrence gives the exact elementary evaluation
\[
\operatorname{circleTax}R\,n
=\frac{2^{n(n+1)/2}}{R^n},
\]
\[
\operatorname{circleTax}R\,3=\frac{64}{R^3},
\qquad
\operatorname{circleTax}R\,4=\frac{1024}{R^4}.
\tag{7.2}
\]
The normalized coefficient price is
\[
\operatorname{costNote}n\,R
=\frac{2^{n(n+1)/2}}{n!\,R^n},
\]
\[
\operatorname{costNote}3\,R=\frac{32}{3R^3},
\qquad
\operatorname{costNote}4\,R=\frac{128}{3R^4}.
\tag{7.3}
\]

The one-step complex derivative estimate `Work.F02.fderiv_bound` and the
atom extension estimates behind `term_vault` are imported analytic
suppliers. The radius recursion, exact factorials and subsequent
summability argument are expanded here.

### 7.2 Full path length pays the Fourier strip

For a local atom with stencil in `box d`, `recital_cost` charges
\[
\operatorname{recitalScale}t\,d\,\eta
=\exp\!\left((t+1)^2\eta(4d)\right).
\tag{7.4}
\]
The auxiliary period `village d` contains the entire stencil; it is used
only to read this same local atom. `local_price` then proves the exact
read on every actual period.

`all_ages` fixes
\[
\eta=\frac{\sigma}{8(t+1)^2}.
\]
Hence, for every complete atom \(b\),
\[
\begin{aligned}
&b.\operatorname{budget}(\sigma/2)\,
 \operatorname{recitalScale}t\,b.\operatorname{length}\,\eta\\
&=
\exp\!\left(\frac{\sigma}{2}b.\operatorname{length}\right)
b.\operatorname{magnitude}\,
\exp\!\left(\frac{\sigma}{2}b.\operatorname{length}\right)\\
&=b.\operatorname{budget}\sigma.
\end{aligned}
\tag{7.5}
\]
Thus the summable price already assigned to the full path length pays the
entire complex Fourier growth.

`LocalOracle.circles` differentiates the actual infinite sum after a
summable bound on the derivatives has been established on the smaller
balls. `gathered` then interchanges that actual sum with the finite
translation sum. It obtains one symbol valid on every finite period,
with price
\[
A\,|\operatorname{slotConst}G|^n\,
\operatorname{costNote}(t+1)R.
\tag{7.6}
\]
Every path is still in the series, including distinct long paths ending at
the same plaquette.

### 7.3 Orientation and the exact fourth-derivative witness

The full signed average costs
\[
\operatorname{reflectBill}t\,\eta
=
\exp((t+1)\eta)^{t+1}
=\exp((t+1)^2\eta).
\]
Accordingly `orbit_cost` gives a common `Picture G t` with price
\[
A\,
\exp((t+1)^2\eta)\,
|\operatorname{slotConst}G|^n\,
\operatorname{costNote}(t+1)R
\tag{7.7}
\]
and an exact `Recorded` identity for the full `turnSeries` on every
`Side m`.

For the active invocation `orbit_cost G 3 3`, whose input atom width is
the source local variable \(w>0\),
\[
\tau=\frac{w}{128},
\]
and the actual supplied radius \(R>0\), chosen for input width \(w/2\),
gives the exact witness
\[
B=
\exp(w/8)\,
|\operatorname{slotConst}G|^3\,
\frac{128}{3R^4}.
\tag{7.8}
\]
If the whole cubic atom family has price \(AK\) at width \(w\), its
whole fourth normalized derivative has price
\[
AKB
=
AK\,\exp(w/8)\,
|\operatorname{slotConst}G|^3\,
\frac{128}{3R^4}
\tag{7.9}
\]
at width \(w/128\), simultaneously on every period. The existence of \(R\)
is part of the actual analytic supplier; this calculation does not assign
it an unsupported numerical value.

Sources: `Shape/LocalOracle.lean`: `circleTax`, `outline`, `circles`,
`mixtape_cost`, `recitalScale`, `costNote`, `recital_cost`, `local_price`,
`gathered`, `reflectBill`, `bleed_cap`, `bleed_record`;
`Shape/ClassicalMatch.lean`: `term_vault`, `term_size_bank`, `all_ages`,
`orbit_cost`.

## 8. Successive cubic and quartic extraction, on the same action

### 8.1 One extraction

`Reward/Choices.box_unit` fixes \(G,\sigma>0,t\ge2\) and chooses
\(w>0,w\le\sigma,D\ge0\) before:

- every sequence \(m\) with \((m\,i).\mathrm{val}\to\infty\);
- every actual family \(F\,i:\operatorname{Link}G(m\,i)\to\mathbb R\);
- every \(A\ge0\).

It assumes, for every \(i\), `Pointwise (F i)` and `Rays (t+1) (F i)`,
and one `HasRecord F σ A t`. `Pointwise` includes analytic, signed,
constant-color and actual gauge-germ identities.

If `strokes` returns \(\eta,K\), its exact output price is
\[
w=\eta,\qquad D=K\,\operatorname{inkCost}G\,t\,\eta.
\]
It produces one \(a:\operatorname{Skin}G\,t\) such that
\[
\operatorname{AtomWall}(\operatorname{issue}a)\,w\,(AD),
\]
\[
\forall i,\quad
\operatorname{Rays}(t+2)
(F\,i-\operatorname{turnSeries}(\operatorname{issue}a)).
\tag{8.1}
\]
The proof combines the lower derivative vanishing `turns_low` with the
complete top derivative equality `colors_align`. It does not truncate
`turnSeries` to its leading homogeneous polynomial.

### 8.2 The quartic family is extracted after the full cubic subtraction

`gateReady` assumes one common \(A\ge0\), exact records at orders \(3,4\),
and `Rays 3` for every \(F\,i\). Its source choices, in order, are:

\[
\operatorname{box\_unit}(G,\sigma,2)
\rightsquigarrow (w,K),
\]
\[
\operatorname{orbit\_cost}(G,3,3,w)
\rightsquigarrow(\tau,B),
\]
\[
a=\min(\sigma,\tau),
\]
\[
\operatorname{box\_unit}(G,a,3)
\rightsquigarrow(v,b),
\]
\[
c=(1+KB)b,\qquad
\eta=\min(w,v),\qquad C=K+c.
\tag{8.2}
\]
These choices all precede \(m,F,A\).

The first extraction supplies \(X:\operatorname{Skin}G\,2\) with
\[
\operatorname{AtomWall}(\operatorname{issue}X)\,w\,(AK),
\]
\[
\operatorname{Rays}4
(F\,i-\operatorname{turnSeries}(\operatorname{issue}X)).
\]
By (7.9), the complete function
\[
E\,i=\operatorname{turnSeries}(\operatorname{issue}X)
\]
has `HasRecord E a (A*K*B) 3`. Therefore the actual residual \(F-E\)
has fourth-order record price
\[
A+AKB=A(1+KB).
\]
The second extraction supplies \(Y:\operatorname{Skin}G\,3\) with
\[
\operatorname{AtomWall}(\operatorname{issue}Y)\,v\,
\bigl((A+AKB)b\bigr)
=
\operatorname{AtomWall}(\operatorname{issue}Y)\,v\,(Ac).
\tag{8.3}
\]
Both families can be charged at width \(\eta\) with the common budget
\[
A(K+c)=A\bigl(K+(1+KB)b\bigr).
\tag{8.4}
\]
The conclusion, for all periods in the same sequence, is
\[
\boxed{
\operatorname{Rays}5
\left(
F\,i
-\operatorname{turnSeries}(\operatorname{issue}X)
-\operatorname{turnSeries}(\operatorname{issue}Y)
\right).
}
\tag{8.5}
\]
The quartic family therefore matches the fourth derivative remaining after
the whole cubic path activity, including its own fourth derivative, has
been subtracted.

### 8.3 The quadratic baseline is also the complete nonlinear baseline

The baseline used by `readyAssembly` is `inputSeries p (blank B G)`.
It contains the actual Wilson term and the full square of the actual
row-path field. `quadratic_write` proves
\[
\operatorname{quadratic}p\,R(\operatorname{input}G\,m\,a)
=
p.\operatorname{direct}\,\operatorname{WilsonQ}G\,m\,a
+
\operatorname{chorus}
\left(i\mapsto\operatorname{aTerm}(\operatorname{gramPath}R\,i)\right)
m\,a .
\tag{8.6}
\]
`gramPath` contains every ordered pair of row paths, with the original
factor \(1/2\). `gram_budget` charges their full double sum by
\[
\operatorname{gramCost}G\,C
=
|\operatorname{PlaqAxes}|\,
C^2\,\frac{|\operatorname{ColorIndex}G|}{2}.
\tag{8.7}
\]
`column_price` combines the exact Wilson record and these complete row
pairs, then averages all signed orientations. Its witnesses depend on
\(G,t,\sigma,C,Z\), before the actual clip and path, provided
\(p.\operatorname{direct}\le Z\) and `BankRows R σ C`.

`readyAssembly` fixes \(G,\sigma>0,\sigma_0>0,A\in\mathbb R,Z\ge0\).
The later actual root-strip receipt supplies any needed nonnegative root
budget. It sets
\[
k=\operatorname{rowPrice}\sigma_0\,A,
\]
obtains the order-three and order-four baseline quotes \((v,P)\), \((w,Q)\),
and chooses
\[
a=\min(\sigma,\min(v,w)).
\]
The `gateReady` witnesses at this width are \(x,J\). All of these are
chosen before the actual bed, clip, period sequence and action.

For the later actual \(E\), assume
\[
B.\operatorname{roots.strip}\sigma_0\,A,\quad
\operatorname{Floor}B\,p\,1\,b\,z,\quad p.\operatorname{direct}\le Z,
\]
\[
\forall i,\ \operatorname{Pointwise}(E\,i),\qquad
\operatorname{Rays}3
(E\,i-\operatorname{inputSeries}p(\operatorname{blank}B\,G)),
\]
\[
M\ge1,\quad
\operatorname{HasRecord}E\,\sigma\,M\,2,\quad
\operatorname{HasRecord}E\,\sigma\,M\,3.
\]
Here \(b,z\) are the later `Floor` parameters in the source proof's
binders; neither is the strip width \(a=\min(\sigma,\min(v,w))\).
Subtracting the actual baseline gives the common record budget
\[
M+P+Q.
\]
The price comparison is exactly
\[
\begin{aligned}
&M(1+P+Q)J-(M+P+Q)J\\
&\qquad=(M-1)(P+Q)J\ge0 .
\end{aligned}
\tag{8.8}
\]
Thus the two actual atom families satisfy
\[
\operatorname{AtomWall}(\operatorname{issue}X)\,x
\bigl(M(1+P+Q)J\bigr),
\]
\[
\operatorname{AtomWall}(\operatorname{issue}V)\,x
\bigl(M(1+P+Q)J\bigr).
\tag{8.9}
\]

For **every** loop family \(f:\mathbb N\to\operatorname{Atom}G\,2\), the
source identity `intent` gives
\[
\begin{aligned}
&\operatorname{intended}p
(\operatorname{emitBase}G\,B\,f(\operatorname{issue}X)
                              (\operatorname{issue}V))\\
&\qquad=
\operatorname{inputSeries}p(\operatorname{blank}B\,G)
+\operatorname{turnSeries}(\operatorname{issue}X)
+\operatorname{turnSeries}(\operatorname{issue}V).
\end{aligned}
\tag{8.10}
\]
The loop family is not part of the classical main term; it remains an
arbitrary complete family here and is supplied by the loop construction
next. The same full classical action satisfies `Rays 5` after subtraction
of (8.10).

Sources: `Reward/Choices.lean`: `box_unit`, `gateReady`, `readyAssembly`;
`Shape/ClassicalMatch.lean`: `gram_budget`, `quadratic_write`,
`column_price`, `intent`, `AtomWall`, `HasRecord.sub`.

## 9. One output contains the full row, cubic, quartic and loop families

The active `colorReady` first calls `readyAssembly` and `chooseSym`, before
the later sequences of periods and physical data. It produces exactly
\[
T=
\operatorname{emitBase}G\,C
(\operatorname{issue}g)
(\operatorname{issue}wq)
(\operatorname{issue}e),
\tag{9.1}
\]
with
\[
T.\operatorname{row}=\operatorname{rowPath}C,\qquad
\operatorname{Attached}C\,T.
\]
The full loop-family payment is
\[
\left(
\Phi+
|\operatorname{alphaPay}i\,\alpha|\,
\operatorname{bedCharge}(\min(\sigma,w))M
+R
\right)D.
\tag{9.2}
\]
The full cubic and quartic payment is \(XK\). For every later positive
output width \(s'\le s\) and every \(A',\Lambda'\) satisfying
\[
\operatorname{rowPrice}w\,M\le A',\qquad
XK\le A',
\]
\[
\left(
\Phi+
|\operatorname{alphaPay}i\,\alpha|\,
\operatorname{bedCharge}(\min(\sigma,w))M
+R
\right)D\le\Lambda',
\]
the same \(T\) satisfies `T.Bounds q s' A' Λ'`.

For every finite-period member of the input sequence, `achieved` turns
the actual `Rays 5` identity into
\[
\operatorname{ClassicalMatch}(F\,i)\,p\,q\,U\,T(\rho\,i).
\]
By the literal definition, this means
\[
\forall j\le4,\ \forall t:(S\,i).\operatorname{Choices},\qquad
\operatorname{SameJet}j
\left(x\mapsto\operatorname{tested}(F\,i)t\,p\,U\,x((\rho\,i)x)\right)
\left(x\mapsto\operatorname{mainTerm}q\,T(\operatorname{represent}x)\right).
\tag{9.3}
\]
Both functions are analytic at zero and their entire \(j\)-linear
derivatives agree. The choice used to construct the record does not restrict
this final quantifier.

The same output also satisfies the actual `FiniteBound` whenever
\[
\operatorname{waveBank}G\,\varepsilon j
\le\Theta\,\Omega\,
\exp\!\bigl(-g(c\,j).\operatorname{val}\bigr).
\tag{9.4}
\]
The whole kinetic-form identification, loop moment conditions, exact
`alphaPay` normalization and full wave comparison were reconstructed in
`one_loop_supplier_provenance.md` and
`one_loop_coefficient_derivation.md`. They are retained with their
existing hypotheses here.

The upstream analytic datum required for (9.3), the physical lower
derivatives through order two, is `violet`. It uses the actual
`Critical`, `HeatG`, input/output `Floor`, `Sworn` and `Attached` receipts.
The argument in this unit starts from that same lower-jet supplier;
it does not independently postulate a second classical background.

Sources: `Reward/Choices.lean`: `chooseSym`, `colorReady`;
`Next/STATIONARY/Loops/Curvature.lean`: `violet`, `achieved`,
`draft_pipe`; `PCalc/Chart.lean`: `SameJet`, `ClassicalMatch`.


## 10. The paid real-ball derivative service

The source `Brush n u d f x` means exactly
\[
f\in C^n\text{ at }x,\qquad d\ge0,\qquad
\forall i\le n,\quad
\|\operatorname{iteratedFDeriv}_{\mathbb R}i\,f\,x\|
\le u\,d^i.
\tag{10.1}
\]
These are complete multilinear operator norms.

For the following actual `Shellac` statements, the source domain is
\[
\operatorname{Positions}(\operatorname{Uniform.Primary}c\,G).
\]
The source `tint G (Exterior.Body 1 c)` is the full linear equivalence to the real color-valued
link field; `represent` exponentiates that complete link field.

The four actual functions are
\[
\begin{aligned}
\operatorname{shaft}F\,T\,\rho\,k\,x
&=
\operatorname{Lapis.table}F\,k\,T.\operatorname{up}\,
T.\operatorname{high}
\bigl(x,\operatorname{Lapis.orbit}F\,\rho\,x\bigr),\\
\operatorname{cedar}F\,T\,\rho\,k\,x
&=
\operatorname{mainTerm}T.\operatorname{low}\,T.\operatorname{down}
(\operatorname{represent}(\operatorname{tint}G(\operatorname{Exterior.Body}1\,c)x))
-\operatorname{shaft}F\,T\,\rho\,k\,x,\\
\operatorname{hum}F\,T\,A\,\rho\,k\,x
&=
\operatorname{mist}F\,A\,T.\operatorname{up}
\bigl(x,\operatorname{Lapis.orbit}F\,\rho\,x\bigr)
+\operatorname{Lantern.shade}
(\operatorname{Lapis.gram}F\,T.\operatorname{up}
 T.\operatorname{high}\,\rho\,k)x,\\
\operatorname{shed}F\,T\,A\,\rho\,\alpha\,k\,x
&=
\operatorname{draft}\alpha\,T.\operatorname{down}\,
T.\operatorname{low}(\operatorname{tint}G(\operatorname{Exterior.Body}1\,c)x)
-\operatorname{hum}F\,T\,A\,\rho\,k\,x.
\end{aligned}
\tag{10.2}
\]
`Lantern.shade M x` is exactly \(\frac12\log\det(Mx)\), with the actual
full moving Hessian. The source `off f` is exactly
\[
\operatorname{off}f(x)=f(x)-f(0).
\tag{10.3}
\]
The scalar \(f(0)\) is explicit. Its treatment in the complete density is
the separate restoration calculation; the estimates below are estimates
of the declared source function `off f`.

### 10.1 The complete local `Golf` hypothesis

For the source generic \(\phi,\psi,\rho,M\),
`Golf φ ψ ρ M n D u u H` requires:

\[
0<u\le1,\qquad D\ge0,
\]
\[
\forall\|x\|<u,\qquad
\operatorname{Brush}(n+2)\,H\,1\,\rho\,x,
\]
\[
\begin{aligned}
\forall\|z\|\le D,\ \forall t\in[0,1],\
\forall |x.1|<u,\ \forall\|x.2\|<u:\qquad
&\operatorname{Brush}(n+2)\,H\,1\,\phi
  (\operatorname{visit}\rho\,z\,t\,x),\\
&\operatorname{Brush}n\,H\,1\,\psi
  (\operatorname{visit}\rho\,z\,t\,x),
\end{aligned}
\]
\[
\forall\|x\|<u,\ \forall z,\qquad
\operatorname{fderiv}_{\mathbb R}\phi(x,\rho x)(0,z)=0,
\]
\[
\operatorname{dotProduct}(z.\operatorname{ofLp})
\bigl(\operatorname{Matrix.mulVec}(Mx)(z.\operatorname{ofLp})\bigr)
=\operatorname{scratch}(0,z)\phi(x,\rho x),
\]
\[
\forall\|x\|<u,\qquad
Mx\text{ is positive definite},
\]
\[
\operatorname{Brush}n\,H\,1
\bigl(x\mapsto\operatorname{shade}M\,x-\operatorname{shade}M\,0\bigr)x.
\tag{10.4}
\]
The actual substitution is
\[
\phi=\operatorname{Lapis.table}F\,k\,T.\operatorname{up}\,
T.\operatorname{high},
\quad
\psi=\operatorname{mist}F\,A\,T.\operatorname{up},
\]
\[
\rho=\operatorname{Lapis.orbit}F\,\rho,
\qquad
M=\operatorname{Lapis.gram}F\,T.\operatorname{up}\,
T.\operatorname{high}\,\rho\,k.
\]
The right-hand \(\rho\) is the actual physical graph; the repeated letter is
the source substitution, not an independently selected graph.

Here `ofLp` is the source's unchanged underlying finite vector; the full
matrix acts on that vector. The actual producer is `Lapis.illuminates`
in `Lapis/Quarry.lean`, consumed by `Sienna.courtyard` in
`Sienna/Crone.lean` and then `Sienna.reaches`.

In `Quarry.lean`'s own scope, \(D\) is the cardinality bound,
\(D'\ge0\) is the fluctuation radius, and \(c'\) bounds both
\(|\operatorname{Site}f|\) and \(|F.\operatorname{Free}|\). They satisfy
\[
1\le D,\quad |\operatorname{Joint}F\,G|\le D,\quad
|\operatorname{Site}f|\le c',\quad |F.\operatorname{Free}|\le c',
\]
\[
0<u\le1,\quad0<v\le1,\quad
u\le(A.\operatorname{tables}b\,S.\operatorname{patch}).\operatorname{horizon},
\]
\[
\begin{aligned}
&\operatorname{Before.Service.trailCost}
(A.\operatorname{tables}b\,S.\operatorname{patch})(n+3)u+vD'
<(A.\operatorname{tables}b\,S.\operatorname{patch}).\operatorname{initial},\\
&\operatorname{Before.Service.trailCost}
(A.\operatorname{tables}b\,S.\operatorname{patch})(n+3)u+vD'<1,\\
&\operatorname{Uniform.shade}G\left[
\operatorname{Before.Service.trailCost}
(A.\operatorname{tables}b\,S.\operatorname{patch})(n+3)u+vD'
\right]\le O.\operatorname{radius}/2.
\end{aligned}
\]
With `Larger S`, `p.Bounds b σ C Λ`, `A.Service F b p ρ`,
`LocalRatio O`, and `E : FiberFee O ((n+3)+1)`, the actual conclusion is
\[
\begin{aligned}
\operatorname{Golf}&(\operatorname{Lapis.table}F\,k\,p\,b)
(\operatorname{Lapis.mist}F\,O\,p)
(\operatorname{Lapis.orbit}F\,\rho)
(\operatorname{Lapis.gram}F\,p\,b\,\rho\,k)\\
&n\,D'\,u\,v\,
(\operatorname{pam}n\,O\,b\,S.\operatorname{patch}\,A\,D\,c'\,E\,\Lambda).
\end{aligned}
\]
The five source derivative prices in `pam` charge the entire graph,
classical action, atom sum, chart Jacobian and moving log determinant:
\[
\begin{aligned}
&\operatorname{pam}n\,O\,b\,S.\operatorname{patch}\,A\,D\,c'\,E\,\Lambda\\
={}&D\,\operatorname{lensT}n(A.\operatorname{tables}b\,S.\operatorname{patch})D
+\operatorname{mineshaft}n(A.\operatorname{tables}b\,S.\operatorname{patch})D\\
&+\operatorname{atomW}G(n+4)A.Z\,\sigma\,\Lambda\,D\,c'
+c'\operatorname{taxR}(n+4)E.\operatorname{cost}\,G\\
&+\operatorname{thickness}(A.\operatorname{tables}b\,S.\operatorname{patch})n\,D.
\end{aligned}
\]
The source combines `luminous`, `trench`, `pen`, `patented`, `heart`
and `wakes`; `courtyard` supplies the displayed radius conditions from
the same `Pigment` receipt. These analytic producers remain imported
here. Existence of the stationary graph alone does not imply (10.4).

### 10.2 Output action derivatives are paid separately

The source `BareRates.pre G σ C n` contains actual witnesses
\[
Z,\ X,\qquad
\operatorname{PaintSupply}G\,n\,Z,\qquad
\operatorname{SquarePay}G\,n\,Z\,\sigma\,C\,X .
\tag{10.5}
\]
`BareRates.offered` supplies them before the actual finite period and
path. In the source's local \(L=(\operatorname{ratio}1).\operatorname{count}\)
and \(a=\operatorname{entryWidth}n\,L\,\sigma\), its complete positive bill is
\[
\begin{aligned}
\operatorname{BareRates.bill}J\,p
={}&1+
|\operatorname{mainCost}G\,n\,J.Z\,J.X\,\sigma\,C\,p\,L|\\
&+|\operatorname{PlaqAxes}|\,
|\operatorname{quadCost}G\,n\,J.Z\,J.X\,\sigma\,C\,p\,L|\,
\operatorname{countCost}(a/2)\\
&+|\operatorname{atomCost}G\,J.Z\,\sigma\,n\,2|\,
\operatorname{countCost}(a/2).
\end{aligned}
\tag{10.6}
\]
This ratio-one construction is only an exact reindexing used to price
`represent` on the actual period. It does not replace the physical
`StepData` or its stationary graph.

`bareSocket` applies for
\[
T.\operatorname{down.Bounds}T.\operatorname{low}\,\sigma\,C\,\Lambda,
\qquad \|x\|<1,
\]
and supplies both the complete main-term derivatives and the complete
`draft α` derivatives. Their `Scatter` prices are respectively
\[
\operatorname{BareRates.bill}J\,T.\operatorname{low},
\]
\[
(1+|\alpha|+\Lambda)
\operatorname{BareRates.bill}J\,T.\operatorname{low}.
\tag{10.7}
\]
The atom/row derivative estimates inside `PaintSupply`, `SquarePay` and
`bareSocket` remain imported here; their exact funded outputs have been
read.

### 10.3 Exact composition and auxiliary volume prices

The source `clump` is
\[
\operatorname{clump}n\,p\,v
=n!\,v\,[1+(1+p)\cdot1]^n .
\]
For the full graph \(x\mapsto(x,\operatorname{Lapis.orbit}F\,\rho\,x)\),
the source `vill` uses the price
\[
1+H+(1+H)=2+2H.
\]
Therefore
\[
\boxed{\operatorname{wood}n\,H=n!\,H(4+2H)^n.}
\tag{10.8}
\]
It bounds the full `shaft` at every \(\|x\|<u\), and
\(\operatorname{wood}n\,H+H\) bounds
`hum − shade(gram) 0`.

For the source scalar \(M\), assume
\[
1\le M,\qquad
|\operatorname{Uniform.Primary}c\,G|\le M.
\tag{10.9}
\]
`tollS M n C` is exactly \(M^nC\).
The source `ratifyS` converts the already-funded `Scatter` receipt into
the complete multilinear operator norm with this explicit auxiliary
volume cost. No period-independent replacement of \(M^n\) is made.

Combining (10.7)–(10.9) gives the source prices
\[
\boxed{
\operatorname{kinBill}n\,J\,p\,M\,H
=
M^n\operatorname{BareRates.bill}J\,p
+n!\,H(4+2H)^n,
}
\tag{10.10}
\]
\[
\boxed{
\begin{aligned}
\operatorname{cryo}J\,p\,M\,H\,\alpha\,\Lambda
={}&
M^n(1+|\alpha|+\Lambda)
\operatorname{BareRates.bill}J\,p\\
&+n!\,H(4+2H)^n+H .
\end{aligned}}
\tag{10.11}
\]
`sticks` and `hills` prove, for every \(\|x\|<u\), every \(1\le i\le n\),
\[
\|\operatorname{iteratedFDeriv}_{\mathbb R}i
(\operatorname{cedar}F\,T\,\rho\,k)x\|
\le \operatorname{kinBill}n\,J\,T.\operatorname{low}\,M\,H ,
\tag{10.12}
\]
\[
\|\operatorname{iteratedFDeriv}_{\mathbb R}i
(\operatorname{shed}F\,T\,A\,\rho\,\alpha\,k)x\|
\le \operatorname{cryo}J\,T.\operatorname{low}\,M\,H\,\alpha\,\Lambda .
\tag{10.13}
\]
Both actual residuals are \(C^n\) throughout that ball.

Sources: `AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Brush.lean`:
`normJ`, `Brush`; `PhysicalNext/RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP/Lantern/Port.lean`:
`Golf`, `shade`; `Lantern/Peg.lean`: `clump`, `composite`;
`Lapis/Lapses.lean`: `tollS`, `ratifyS`; `Lapis/Quarry.lean`: `pam`,
`illuminates`; `Sienna/Crone.lean`: `courtyard`;
`Sienna/Canvas.lean`: `receiptS`, `reaches`;
`Planned/STATIONARY_JET_PORT/AtHome.lean`: `BareRates.pre`,
`BareRates.offered`, `BareRates.bill`, `bareSocket`;
`Shellac/Proof.lean` and `Shellac/Turmeric.lean`.

## 11. The actual Taylor inequality, with every order and radius

The source `Shellac.pools` is a real Banach-space statement.
Its source variables are \(f,E,F,n,k,a,b,C\). It assumes
\[
0<a\le1,\quad k\le n,\quad C\ge0,\quad b\ge0,
\]
\[
\forall y\in B(0,a),\quad f\in C^n\text{ at }y,
\]
\[
\forall k\le i\le n,\ \forall y\in B(0,a),\qquad
\|\operatorname{iteratedFDeriv}_{\mathbb R}i\,f\,y\|\le C,
\]
\[
\forall i<k,\qquad
\|\operatorname{iteratedFDeriv}_{\mathbb R}i\,f\,0\|\,a^i\le b.
\tag{11.1}
\]
It proves, for every \(y\in B(0,a)\),
\[
\boxed{
\operatorname{Brush}n\,(Ca^k+kb)\,a^{-1}\,f\,y .
}
\tag{11.2}
\]

Here is the complete descending estimate used in its proof:
\[
\forall i\le k,\ \forall y\in B(0,a),\qquad
\|\operatorname{iteratedFDeriv}_{\mathbb R}i\,f\,y\|a^i
\le Ca^k+(k-i)b.
\tag{11.3}
\]
At \(i=k\), it is the assumed \(k\)-th derivative estimate.
For the step from \(i+1\) to \(i\), the mean-value inequality on the
convex ball gives
\[
\begin{aligned}
&\left\|
\operatorname{iteratedFDeriv}_{\mathbb R}i\,f\,y
-\operatorname{iteratedFDeriv}_{\mathbb R}i\,f\,0
\right\|\\
&\qquad\le
\frac{Ca^k+(k-i-1)b}{a^{i+1}}\,\|y\|\\
&\qquad\le
\frac{Ca^k+(k-i-1)b}{a^{i+1}}\,a .
\end{aligned}
\]
Multiply by \(a^i\), add the origin bound \(b\), and use
\(a^{i+1}=a^i a>0\):
\[
\begin{aligned}
\|\operatorname{iteratedFDeriv}_{\mathbb R}i\,f\,y\|a^i
&\le Ca^k+(k-i-1)b+b\\
&=Ca^k+(k-i)b.
\end{aligned}
\tag{11.4}
\]
For \(k\le i\le n\), \(0<a\le1\) gives \(a^i\le a^k\), so
\[
\|\operatorname{iteratedFDeriv}_{\mathbb R}i\,f\,y\|a^i
\le Ca^k\le Ca^k+kb .
\]
Dividing by \(a^i>0\) proves every order in (11.2).

This is an exact, deliberately nonoptimal Taylor inequality. No unpriced
remainder symbol is introduced.

### 11.1 Classical matching gives the fifth-power payment

For every choice \(k:S.\operatorname{Choices}\), the actual
`ClassicalMatch` gives
\[
\operatorname{iteratedFDeriv}_{\mathbb R}i
(\operatorname{cedar}F\,T\,\rho\,k)0=0
\qquad(0\le i<5).
\tag{11.5}
\]
The source transports these whole multilinear equalities by the full
`tint` equivalence. In particular `cedar 0 = 0`, so
`off cedar = cedar`.

Assume all of (10.4), (10.9), the output path bound and bare-rate receipt,
together with \(5\le n\). Insert (10.12) and (11.5) into `pools` with
\(a=u,k=5,b=0\). For every \(\|X\|<u\), `unshine` proves
\[
\boxed{
\operatorname{Brush}n
\left(
\operatorname{kinBill}n\,J\,T.\operatorname{low}\,M\,H\;u^5
\right)
u^{-1}
\left(\operatorname{off}(\operatorname{cedar}F\,T\,\rho\,k)\right)X .
}
\tag{11.6}
\]
It also proves separately
\[
\operatorname{fderiv}_{\mathbb R}
(\operatorname{cedar}F\,T\,\rho\,k)0=0.
\]
Expanding the price in (11.6), every \(0\le i\le n\) obeys
\[
\boxed{
\begin{aligned}
&\left\|
\operatorname{iteratedFDeriv}_{\mathbb R}i
\left(\operatorname{off}(\operatorname{cedar}F\,T\,\rho\,k)\right)X
\right\|\\
&\quad\le
\left(
M^n\operatorname{BareRates.bill}J\,T.\operatorname{low}
+n!\,H(4+2H)^n
\right)u^5u^{-i}.
\end{aligned}}
\tag{11.7}
\]

### 11.2 The complete pointwise multilinear comparison is also available

`Planned.JetPort.onMeeting`, in `Planned/STATIONARY_JET_PORT/Enclosures.lean`, retains an explicit counting-volume
bound. In that theorem's own local definitions,
\[
U(y)=\operatorname{tested}B\,t\,p\,R\,y(g\,y),\qquad
W(y)=\operatorname{mainTerm}q\,R'(\operatorname{represent}y),
\]
\[
Y=A.\operatorname{tables}p\,S.\operatorname{patch},\qquad
M=\operatorname{townCost}G,\qquad
r=\min(Y.\operatorname{horizon},1),
\]
\[
\begin{aligned}
C={}&
\operatorname{reception}G\,M\,5
(\operatorname{classicalRate}Y\,N)
(\operatorname{classicalBill}Y\,N)\\
&+
\operatorname{reception}G\,M\,5
(\operatorname{dial}\mu'(N+3))
(\operatorname{BareRates.bill}J\,q).
\end{aligned}
\]
Under the actual `A.Service B p R g`, input/output `Bounds`,
`Larger S`, the declared patch/kernel equalities, \(5\le N+3\) and
`ClassicalMatch B p q R R' g`, it supplies \(r>0,C>0\) and
\[
\begin{aligned}
\forall i\le5,\ \forall\|x\|<r,\
\forall v:\operatorname{Fin}i\to\operatorname{In}G\,c,\qquad
&\left|
\operatorname{iteratedFDeriv}_{\mathbb R}i\,U\,x\,v
-\operatorname{iteratedFDeriv}_{\mathbb R}i\,W\,x\,v
\right|\\
&\le
|\operatorname{Site}c|\,C\,
\|(\operatorname{tint}G(\operatorname{Exterior.Body}1\,c))^{-1}x\|^{5-i}
\prod_j\|(\operatorname{tint}G(\operatorname{Exterior.Body}1\,c))^{-1}(v\,j)\|.
\end{aligned}
\tag{11.8}
\]
The whole tuple \(v\) is arbitrary. The exact \(|\operatorname{Site}c|\)
factor remains in the assertion. This is an additional active client
(`Fare/Verm.lean`), not a claim that a global action's Taylor remainder
has a volume-free operator norm.

Sources: `Shellac/Pine.lean`: `pools`; `Shellac/Proof.lean`:
`sticks`, `unshine`; `Planned/STATIONARY_JET_PORT/Enclosures.lean`:
`jetSmall`, `afterSameJets`, `onMeeting`.


## 12. The loop remainder retains its linear and quadratic errors

Continue with all hypotheses of Section 11.1. The additional actual requirements
in `Turmeric.sputter` and `Smug.swain` are
\[
|\operatorname{Site}c|\le M,\qquad
\rho0=0,\qquad \operatorname{LocalRatio}A,
\]
\[
\operatorname{FiniteBound}F\,T.\operatorname{up}\,T.\operatorname{down}\,
T.\operatorname{high}\,T.\operatorname{low}\,
\alpha\,A\,\rho\,\Theta\,\gamma\,p,
\qquad \Theta>0,\quad p\ge0,
\tag{12.1}
\]
and the actual `S.patch.Branches S.kernel G` receipt.
Here \(p\) is the source's real `FiniteBound` amplitude in this section,
not the clip from earlier sections.

`thermalP` identifies the actual thermal function, as a germ at zero,
with `hum` on the complete real field. Its proof keeps
\(\frac12\log\det(\operatorname{gram})\) and the complete chart-Jacobian sum.

### 12.1 Full second derivative from the all-wave estimate

`FiniteBound.wave_price` bounds every pair of full lattice waves,
including every allowed full color amplitude. The source
`Glowing.confer` converts that full-wave estimate into a bilinear bound;
`sputter` retains its stated finite-dimensional costs.

The source definitions are
\[
\operatorname{sailAmt}M\,G
=M^4(\operatorname{Uniform.shade}G)^2M
=M^5(\operatorname{Uniform.shade}G)^2,
\]
\[
\begin{aligned}
A_0
&=\operatorname{tollS}M\,2
\left(
\operatorname{sailAmt}M\,G\,
[\Theta p\exp(-\gamma c.\operatorname{val})]
\right)\\
&=M^7(\operatorname{Uniform.shade}G)^2
  \Theta p\exp(-\gamma c.\operatorname{val}).
\end{aligned}
\tag{12.2}
\]
\(A_0\) is the source local notation in `Smug.lean`.
The exact conclusion is
\[
\left\|
\operatorname{iteratedFDeriv}_{\mathbb R}2
(\operatorname{shed}F\,T\,A\,\rho\,\alpha\,k)0
\right\|\le A_0.
\tag{12.3}
\]
The factor \(M^7\) has not been suppressed, and no one-wave coefficient has
been substituted for the complete bilinear form.

### 12.2 Full first derivative from the actual scalar identity

`Proof.merit` is the exact identity
\[
\begin{aligned}
\operatorname{harmony}T\,B\,\beta\,\alpha\,x
={}&
\log(\operatorname{solar}F\,A\,\beta)\\
&+\operatorname{pigment}F\,T\,A\,\rho\,\beta\,k\,D\,x\\
&+\operatorname{lack}F\,T\,A\,B\,\rho\,\beta\,k\,D\,x\\
&+\beta\,\operatorname{cedar}F\,T\,\rho\,k\,x\\
&+\operatorname{shed}F\,T\,A\,\rho\,\alpha\,k\,x .
\end{aligned}
\tag{12.4}
\]
The source `chant` gives the derivative of the left side at zero as zero.
Equation (11.5) gives the derivative of `cedar` at zero as zero.
Thus, as an equality of complete linear functionals,
\[
\begin{aligned}
&\operatorname{fderiv}_{\mathbb R}
(\operatorname{shed}F\,T\,A\,\rho\,\alpha\,k)0\\
&\quad=
-\operatorname{fderiv}_{\mathbb R}
(\operatorname{pigment}F\,T\,A\,\rho\,\beta\,k\,D)0\\
&\qquad
-\operatorname{fderiv}_{\mathbb R}
(\operatorname{lack}F\,T\,A\,B\,\rho\,\beta\,k\,D)0 .
\end{aligned}
\tag{12.5}
\]
Under the source inputs
\[
\operatorname{Brush}1\,v\,1
(\operatorname{lack}F\,T\,A\,B\,\rho\,\beta\,k\,D)0,
\]
\[
\operatorname{Brush}1\,d\,1
(\operatorname{pigment}F\,T\,A\,\rho\,\beta\,k\,D)0,
\]
`smuts` gives
\[
\left\|
\operatorname{fderiv}_{\mathbb R}
(\operatorname{shed}F\,T\,A\,\rho\,\alpha\,k)0
\right\|\le v+d.
\tag{12.6}
\]
Production of these two actual scalar-function receipts remains with the
separate density/restoration unit. Neither error has been set to zero.

### 12.3 Apply the actual Taylor inequality at order three

For `off shed`, the origin value is exactly zero; positive derivatives
are unchanged by `off`. Equations (12.3), (12.6) give the source's common
origin price
\[
b=(v+d)u+A_0u^2.
\]
For \(i=0,1,2\), respectively,
\[
0\le b,\qquad
\|\operatorname{fderiv}_{\mathbb R}
\left(\operatorname{off}(\operatorname{shed}F\,T\,A\,\rho\,\alpha\,k)\right)0\|u
\le(v+d)u\le b,
\]
\[
\|\operatorname{iteratedFDeriv}_{\mathbb R}2
\left(\operatorname{off}(\operatorname{shed}F\,T\,A\,\rho\,\alpha\,k)\right)0\|u^2
\le A_0u^2\le b.
\]
`hills` supplies (10.13) for every derivative of order \(3\) through \(n\)
on the same ball. Applying `pools` with \(k=3,a=u\) proves `swain`:
\[
\boxed{
\begin{aligned}
\operatorname{Brush}n\,
\Bigl(&
\operatorname{cryo}J\,T.\operatorname{low}\,M\,H\,\alpha\,\Lambda\;u^3\\
&+3[(v+d)u+A_0u^2]\Bigr)
u^{-1}
\left(
\operatorname{off}(\operatorname{shed}F\,T\,A\,\rho\,\alpha\,k)
\right)x .
\end{aligned}}
\tag{12.7}
\]
After substituting every cost from (10.11), (12.2), this is, for
all \(0\le i\le n\) and \(\|x\|<u\),
\[
\boxed{
\begin{aligned}
&\left\|
\operatorname{iteratedFDeriv}_{\mathbb R}i
\left(
\operatorname{off}(\operatorname{shed}F\,T\,A\,\rho\,\alpha\,k)
\right)x
\right\|\\
\le{}&
\Bigl(
\bigl[
M^n(1+|\alpha|+\Lambda)
 \operatorname{BareRates.bill}J\,T.\operatorname{low}
+n!\,H(4+2H)^n+H
\bigr]u^3\\
&\qquad+3(v+d)u\\
&\qquad+3M^7(\operatorname{Uniform.shade}G)^2
  \Theta p\exp(-\gamma c.\operatorname{val})u^2
\Bigr)u^{-i}.
\end{aligned}}
\tag{12.8}
\]
The factor \(3\) here comes from the three origin orders in `pools`.
It is distinct from the three exchange pairings in the quartic record.

### 12.4 Combining the actual four residual terms

For \(1\le j\le n\), \(\beta>0\), `auster` assumes the actual
`lack` bounds with price \(v\) both at \(x\) and zero, and the actual
`pigment` bound with price \(d\) throughout
\(\overline B(0,\|x\|)\). The exact output is
\[
\begin{aligned}
\operatorname{Brush}j\,
\Bigl(&du+(v+v)
+\beta\operatorname{kinBill}n\,J\,T.\operatorname{low}\,M\,H\,u^5\\
&+\operatorname{cryo}J\,T.\operatorname{low}\,M\,H\,\alpha\,\Lambda\,u^3\\
&+3[(v+d)u+A_0u^2]\Bigr)
u^{-1}
(\operatorname{off}(\operatorname{harmony}T\,B\,\beta\,\alpha))x.
\end{aligned}
\tag{12.9}
\]
The scalar \(\log(\operatorname{solar}F\,A\,\beta)\) cancels exactly under
`off`; its actual normalization remains part of the separate restoration
identity.

Sources: `Shellac/Turmeric.lean`: `thermalP`, `sailAmt`, `sputter`;
`Shellac/Smug.lean`: `smuts`, `swain`, `auster`;
`Shellac/Proof.lean`: `merit`.
The all-wave norm transfer `Glowing.confer` is an imported supplier here.

## 13. Exact radius exponents and the final paid bound

The source `ConnectedActivityE6.Rate G L a w` has the literal meaning
\[
\forall v>a,\quad
\exists\text{ a threshold},\quad
\forall t\text{ above it},\qquad
|w(t)|\le(\operatorname{betaF}G\,t\,L)^v.
\tag{13.1}
\]
There is no claim at the endpoint \(v=a\). \(G,L,a,w\) are fixed before
the threshold. This is a post-\(L\) statement, not an estimate with one
threshold for every block side.

The source file `Sienna/Nuts.lean` defines
\[
\operatorname{vow}=-\frac7{16},
\qquad
\operatorname{eaves}G\,L\,t
=(\operatorname{betaF}G\,t\,L)^{-7/16},
\]
\[
\operatorname{furl}G\,L\,t
=(\operatorname{betaF}G\,t\,L)^{-1}.
\tag{13.2}
\]
For \(\operatorname{betaF}G\,t\,L>0\) and
\[
\frac{\operatorname{betaF}G\,t\,L}{2}\le\beta,
\]
`lamp` proves
\[
0<\operatorname{gStep}\beta
\le2\operatorname{gStep}(\operatorname{betaF}G\,t\,L).
\tag{13.3}
\]
Here `gStep β` is exactly \(1/\sqrt\beta\); the proof uses
\(\beta(\operatorname{gStep}\beta)^2=1\).
The factor \(2\) is the literal source bound.

### 13.1 Complete scope of `pole`

Fix \(G,L,n,\sigma,C\); fixed functions \(f,g,u,w:\mathbb R\to\mathbb R\)
with `Rate G L 0`; fixed \(V>0,\nu>0,C'\), clip \(p\), and
`J : BareRates.pre G σ C n`. The source `Shellac.pole`, in `Shellac/Mars.lean`, chooses one
threshold in \(t\), before every later real \(a,m,\kappa,\beta\) and
every later period \(c\), subject to
\[
\operatorname{Stores.till}t\le c.\operatorname{val},
\]
\[
a=g(t)\operatorname{gStep}(\beta)^2
 +(\operatorname{betaF}G\,t\,L)^{-2},
\quad 1\le u(t),\quad |\kappa|\le|C'|,
\]
\[
0\le m\le Vw(t),\quad 0<\beta,\quad
\frac{\operatorname{betaF}G\,t\,L}{2}\le\beta
\le2\operatorname{betaF}G\,t\,L,
\]
\[
0\le\operatorname{kinBill}n\,J\,p\,\bigl(u(t)\bigr)\,\bigl(f(t)\bigr),
\qquad0\le\operatorname{BareRates.bill}J\,p.
\tag{13.4}
\]
Its exact conclusion is
\[
\boxed{
\begin{aligned}
&a\,\operatorname{eaves}G\,L\,t
+2(\operatorname{betaF}G\,t\,L)^{-2}\\
&+\beta\,
 \operatorname{kinBill}n\,J\,p\,\bigl(u(t)\bigr)\,\bigl(f(t)\bigr)
 (\operatorname{eaves}G\,L\,t)^5\\
&+\operatorname{cryo}J\,p\,\bigl(u(t)\bigr)\,\bigl(f(t)\bigr)\,\kappa\,\bigl(w(t)\bigr)
 (\operatorname{eaves}G\,L\,t)^3\\
&+3\Bigl[
 \bigl((\operatorname{betaF}G\,t\,L)^{-2}+a\bigr)
       \operatorname{eaves}G\,L\,t\\
&\qquad+
 \operatorname{tollS}(u(t))\,2
 \left(
 \operatorname{sailAmt}(u(t))G\ \cdot
 [m\exp(-\nu c.\operatorname{val})]
 \right)
 (\operatorname{eaves}G\,L\,t)^2
 \Bigr]\\
&\qquad\le
(\operatorname{betaF}G\,t\,L)^{-23/20}.
\end{aligned}}
\tag{13.5}
\]
Every term from (12.9) is retained.

### 13.2 Why every term can be paid

In the source's proof, the scalar input \(a\) is dominated by
\[
|g(t)|
\left[2\operatorname{gStep}(\operatorname{betaF}G\,t\,L)\right]^2
+(\operatorname{betaF}G\,t\,L)^{-2}.
\]
This has `Rate G L (-1)` by (13.3) and the exact rate multiplication
theorem.

For fixed \(n\), (10.8) is a polynomial in \(f(t)\), so
`Rate G L 0 f` gives `Rate G L 0` for `wood n (f t)`.
The complete expressions (10.10), (10.11), with \(u,f,w\) of rate zero
and \(|\kappa|\le|C'|\), are therefore charged by rate-zero functions.

The finite-period error is bounded without changing its original period:
\[
m\exp(-\nu c.\operatorname{val})
\le Vw(t)\exp(-\nu\operatorname{Stores.till}t).
\tag{13.6}
\]
`Rate.cutoff` gives any required strict-power payment for the actual
right side; `pole` spends the rate \(-1\). Multiplication by the retained
\((u(t))^7(\operatorname{Uniform.shade}G)^2\) preserves that rate.

All numerical exponents entering (13.5) are therefore:

| Complete term | Exact rate arithmetic |
|---|---:|
| \(a\,\operatorname{eaves}G\,L\,t\) | \(-1-7/16=-23/16\) |
| Two copies of \((\operatorname{betaF}G\,t\,L)^{-2}\) | \(-2\) |
| \(\beta\,\operatorname{kinBill}n\,J\,p\,\bigl(u(t)\bigr)\,\bigl(f(t)\bigr)(\operatorname{eaves}G\,L\,t)^5\) | \(1+5(-7/16)=-19/16\) |
| \(\operatorname{cryo}J\,p\,\bigl(u(t)\bigr)\,\bigl(f(t)\bigr)\,\kappa\,\bigl(w(t)\bigr)(\operatorname{eaves}G\,L\,t)^3\) | \(3(-7/16)=-21/16\) |
| The complete linear error times `eaves` | \(-1-7/16=-23/16\) |
| The complete finite-period quadratic error times `eaves` squared | \(-1+2(-7/16)=-15/8\) |

Each is at most \(-19/16=-38/32\). The source chooses the common,
strictly looser rate
\[
-\frac{37}{32}=-\frac{185}{160}.
\]
The final requested exponent is
\[
-\frac{23}{20}=-\frac{184}{160},
\qquad
-\frac{23}{20}-\left(-\frac{37}{32}\right)=\frac1{160}>0.
\tag{13.7}
\]
The exact definition (13.1) at this strictly looser exponent supplies
(13.5), including all fixed multiplicative factors and finite additions.
No endpoint-rate estimate is asserted.

### 13.3 Actual repeated-step consumer and quantifiers

`Shellac.erudite`, in `Shellac/Sables.lean`, fixes the actual patch \(P\), target \(Q\), order
\(o\), derivative request \(n\ge2\), the stationary derivative service
`M : Before G σ C P.J K ((n+1+2)+3)`, the actual `FiberFee`, the two
required `BareRates.pre` receipts, a `Bolt` bound \(g\), a rate-zero
function \(h\), and \(\Theta,\gamma>0\). It then fixes \(V\) and a positive
scalar charge \(a\), and chooses the threshold before the later physical
objects.

Those later objects must satisfy every source condition:

- the actual patch/kernel equalities `S.patch=P` and `S.kernel=K`;
- `Stores.till t ≤ c.val` and the stated threshold
  `B'.threshold=Pressure.temp t`;
- the actual `Quilt T F (g t)`, fixed high/low clips, and full input/output
  `PathData.Bounds`, with input loop price `loopBill G P.L t` and output
  price \(h(t)\);
- the actual stationary `Service`, `ClassicalMatch` and `FiniteBound`
  on the same graph, \(0\le\gamma'\le h(t)\), and \(|\alpha|\le|V|\);
- the actual
  `Cash W t a P.L Q o p T (Pane.virgin T B β)`;
- the same manifested `Coat` with `X.x=t`, `X.width=o.K`, no flags,
  and the full field identity
  \(X.V=\operatorname{represent}(\operatorname{tint}G(\operatorname{Exterior.Body}1\,c)x)\);
- the full domain restriction
  \[
  \|x\|+2\operatorname{furl}G\,P.L\,t
  <\operatorname{eaves}G\,P.L\,t.
  \]

With all of these hypotheses, the exact conclusion is
\[
0<\operatorname{tramp}T\,B\,\beta\,x,
\]
\[
\boxed{
\operatorname{Brush}n
\bigl((\operatorname{betaF}G\,t\,P.L)^{-23/20}\bigr)
(\operatorname{eaves}G\,P.L\,t)^{-1}
(\operatorname{off}(\operatorname{harmony}T\,B\,\beta\,\alpha))x .
}
\tag{13.8}
\]
The source's internal derivative order is \(n+1+2\ge5\), so the classical
payment (11.6) applies before the output is weakened to order \(n\).

Unfolding (10.1) and (13.2), for every \(0\le i\le n\),
\[
\boxed{
\begin{aligned}
&\left\|
\operatorname{iteratedFDeriv}_{\mathbb R}i
(\operatorname{off}(\operatorname{harmony}T\,B\,\beta\,\alpha))x
\right\|\\
&\qquad\le
(\operatorname{betaF}G\,t\,P.L)^{-23/20+7i/16}.
\end{aligned}}
\tag{13.9}
\]
Equivalently, multiplying the complete \(i\)-linear operator norm by the
\(i\)-th power of the declared radius gives
\((\operatorname{betaF}G\,t\,P.L)^{-23/20}\) for every order. For
\(i=0,1,2,3,4,5\), where present, the unscaled exponents are exactly
\[
-\frac{23}{20},\quad
-\frac{57}{80},\quad
-\frac{11}{40},\quad
\frac{13}{80},\quad
\frac35,\quad
\frac{83}{80}.
\tag{13.10}
\]
Thus this is a small bound on radius-weighted derivatives; it does not
claim that every unscaled high derivative tends to zero.

The auxiliary volume bounds used in Sections 10–12 are provided by the actual
`Quilt` and rate-zero control at this consumer. Their explicit dependence
has not been promoted to a volume-free bound for arbitrary global actions.

Sources: `AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Numerics.lean`:
`Rate`, `Rate.add`, `Rate.mul`, `Rate.pow`, `Rate.power`, `Rate.cutoff`;
`Sienna/Nuts.lean`: `vow`, `eaves`, `furl`, `lamp`, `glim`;
`Shellac/Mars.lean`: `pole`; `Shellac/Sables.lean`: `erudite`.


## 14. Provenance boundary and remaining analytic work

| Status in this unit | Exact claim |
|---|---|
| Derived explicitly | Stationary identities (2.1)–(2.6), with every third/fourth derivative term |
| Derived explicitly | Full inverse identity (3.2), all three negative exchange contractions, their exact source arguments |
| Derived explicitly from actual paid inputs | \(1/6\), \(1/24\), widths \(\sigma/6,\sigma/8\), the full \(3C(EC)\) price, and actual `exchangeYield` |
| Derived explicitly | Cauchy radius recursion, normalized derivative costs, full path-length strip payment, the cubic activity's complete fourth-derivative price |
| Derived explicitly | Sequential `gateReady` and `readyAssembly`, including \(A+AKB\) and \((M-1)(P+Q)J\) |
| Derived explicitly | The complete descending Taylor inequality `pools`; fifth-order `unshine`; third-order `swain` with both lower-derivative errors |
| Derived explicitly | All exponents and the strict \(1/160\) reserve in `pole` |
| Read as active source assembly | The same `emitBase` through `colorReady`/`ceilings` and the actual `erudite` consumer |
| Imported companion | Actual one-loop coefficient, whole kinetic-form identification and all-wave `FiniteBound`; already bound to the independently reviewed one-loop units |
| Imported analytic/geometric frontier | `Stationary.public_venue` in `Joint/FourPoint.lean` and its gauge-orbit production; `moment_track`'s positive full Hessian; their exact matrix contracts are used in Section 3 |
| Imported analytic frontier | `Lift/ManyLegs.dimensionShift` and `Lift/Koszul.wall_lift`; the full multi-leg analytic homotopy and its constants |
| Imported finite-dimensional source implementation | `Lift/Pathways.picker` and its selection implementation; only the unchanged whole physical tensor identity `ink_retain` is used here |
| Imported analytic frontier | `Shape/VertexWeights.setWest` inputs `whiteWilson`, `greyson` and `voile`; `ageGlimpse`'s local text estimates |
| Imported analytic frontier | Atom holomorphic extension behind `term_vault` and the general one-derivative Cauchy estimate `Work.F02.fderiv_bound` |
| Imported analytic frontier | The actual `PaintSupply`/`SquarePay` and `bareSocket` derivative production; `Lapis.illuminates` combines `luminous`/`trench`/`pen`/`patented`/`heart`/`wakes` into the complete `Golf` receipt, consumed by `Sienna.courtyard`/`reaches` |
| Imported bounded client inputs | `Glowing.confer`; the actual `pigment`/`lack` estimates, `chant`, `reaches` and `languid` used in the complete scalar consumer |
| Imported growth estimate | `Fees.route_tail_decay` behind `Rate.cutoff`; the exact multiplication and strict-exponent bookkeeping are expanded here |

The next mathematical producer to expand depends on which boundary is
chosen. The closest unexpanded *extraction* estimate is the
`dimensionShift t 0`/`wall_lift` construction at \(t=2,3\), with every
dependent-leg compatibility retained. The closest unexpanded *remainder*
estimate is `Lapis.illuminates`' six analytic suppliers, the actual
`Pigment` radius production used by `Sienna.courtyard`, and the `PaintSupply`/
`SquarePay` derivative service on the same ball. Neither is certified merely
by the calculations in this note.

The annulus estimates `SliceRows.soft_bills`, `letters_N`, `letters_C`,
`letters_LD`, and the six-channel `Raw.inherit_bills` are different paid
inputs of the existing large-field packet unit. This note has not replaced
those full cubic/quartic/loop/tail activities by their Taylor polynomials.
The present extraction provides the actual complete output families; the
present remainders compare their complete nonlinear actions.

The older file `AnalyticNext/CUBIC_MATCH/Remainder.lean` explicitly calls \(F-\text{baseline}\)
a remainder in its cubic-extraction interface. That term alone is not the
fifth-order real-ball estimate (11.6), nor the actual loop estimate (12.7).

## 15. Check scope

The companion `physical_taylor_extraction_source_registry.json` records
exact source paths, declaration kinds, literal declaration tokens and
lines, file SHA-256 values, pinned source URLs and selected supplier
references. Its checker:

1. verifies each listed source file's SHA-256;
2. compares the independently pinned archive bytes;
3. recognizes exact declarations after masking comments and strings;
4. checks that each listed reference names a registered declaration.

It does **not** elaborate Lean, check the proof kernel, discover the complete
transitive dependency graph, or prove any mathematical statement by text
matching. A record marked `statement_and_proof_body_read` means that body
was directly read; it does not say every theorem it invokes was independently
rederived. Imported suppliers and companions retain that distinction.

No official source or replay state was modified.


