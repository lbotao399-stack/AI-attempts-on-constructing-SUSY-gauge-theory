# Actual density covariance and certification producers

Author: ChatGPT, GPT-6 Astra Pro, `identify_october_source`. Human operator:
Li Botao. Task: `october-pure-reproduction`, Issue #112.
Input project commit: `682f6360f0271a86f725d44f710d76970e974520`.

This unit reconstructs the complete Gaussian/Haar covariance changes, the
cross-forest locality producer used by the physical restoration, and the
numerical producer of `Cash.Renewed`. It also follows the covariance and
locality calculation into the unmasked `Captain.sextant` application.
The derivative estimates supplied by `Flux.launch`, `Flux.coterie`,
`Glass.portal`, and the analytic producers of `Utopia` remain explicit
inputs.

Source pins:

- Committee: `yang-mills-group/YM@b379615f559643d30b49fb2e05e1efb83d755fc8`.
- Original: `yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464`.
- Source-relative paths below begin at `submission/YM/`.
- The registry records the exact declarations, whole-file SHA256 values,
  and original-archive matches. Its checker performs lexical and identity
  checks; it does not run Lean or verify proofs.

The preceding [large-field producer](large_field_packet_producer_derivation.md)
reconstructs the actual `Target.issue → Target.Invoices.vapors →
Cash.circulates` assembly. The preceding
[forest restoration](forest_averaged_restoration_derivation.md) uses the
covariance/locality interfaces expanded here. No new field, gauge selection,
density renormalization, or supersymmetric construction is introduced.

## 1. Full source carrier, probability measures, and density

Fix the original source data
\[
G:\operatorname{Gauge},\quad
P:\operatorname{Teller}G,\quad
c,f:\operatorname{Side},\quad
S:\operatorname{StepData}(c,f),\quad
T:\operatorname{Tube}(G,S),\quad
F:\operatorname{Forest}(S.\mathrm{ratio}),\quad
X:\operatorname{Coat}(T,F).
\]
The source's \(\operatorname{Directions}Gf\) contains the complete color at
every fine bond. Its existing finite Euclidean realization is
\(\operatorname{Air}fG\), with index type
\[
\operatorname{Tubular}fG
=\operatorname{Bond}f\times G.\operatorname{ColorIndex}.
\]
The maps \(\operatorname{stand}\) and \(\operatorname{erect}G\) are the
source's mutually inverse realization of this whole color field; no color
is discarded. We use the source's operator multiplication and
\(\operatorname{dotProduct}\) without expanding colors.

The matrices and mean are literally
\[
\begin{aligned}
X.\mathrm{plate}
&=X.\mathrm{form}^{\mathsf T}X.\mathrm{form}+X.\mathrm{sleepy},\\
X.\mathrm{linearBill}
&=X.\mathrm{form}^{\mathsf T}
  \operatorname{stand}(X.\mathrm{priced}\,0),\\
X.\mathrm{kernelA}
&=X.\mathrm{shutter}.\mathrm{pad}(X.\mathrm{plate}),\\
X.\mathrm{driftM}
&=-X.\mathrm{kernelA}^{\mathsf T}X.\mathrm{linearBill},\\
X.\mu&=\operatorname{erect}G(X.\mathrm{driftM}),\\
X.\mathrm{relating}
&=\frac12\left(X.\mathrm{kernelA}
                   +X.\mathrm{kernelA}^{\mathsf T}\right),\\
X.\mathrm{shreds}
&=X.\mathrm{plate}\,X.\mathrm{relating}-1.
\end{aligned}
\]
The \(\operatorname{form}\) retains the complete source signed-row
normalization
\[
\operatorname{scale}
=\sqrt{(\#\operatorname{Signed})^{-1}}.
\]
The finite windows in \(\operatorname{pad}\) are exactly those in
`Windows.lean`; they contain all colors at each included bond. They are
not a replacement Gram matrix. The covariance is the symmetrized padded
inverse displayed above, and need not equal \(X.\mathrm{plate}^{-1}\).

The native Gaussian measure is
\[
X.\mathrm{dice}
=\operatorname{Poll.sweep}(X.\mathrm{relating})
=\operatorname{multivariateGaussian}(0,X.\mathrm{relating}),
\qquad
X.\mathrm{dice}(\operatorname{univ})=1.
\]
The Haar slice measure is the full probability product
\[
F.\mathrm{order}G
=\operatorname{Measure.pi}
 \bigl(\lambda\,p:F.\mathrm{Free},\,G.\mathrm{probHaar}\bigr).
\]
The complete fixed-forest reference is
\[
(F.\mathrm{order}G).\mathrm{prod}(X.\mathrm{dice}).
\]

### 1.1 Exact Gaussian normalization

For the original finite type \(\iota\), let
\(S:\operatorname{Matrix}\iota\iota\mathbb R\) be positive definite and let
\(x:\operatorname{Poll.Body}\iota\). The source's \(\operatorname{lens}_0\)
is
\[
\operatorname{lens}_0(S,x)
=
\bigl(\sqrt{2\pi}^{\,\#\iota}\bigr)^{-1}
\exp\left(
-\frac{\log\det S}{2}
-\frac{\operatorname{dotProduct}
   (x.\mathrm{ofLp},\,S^{-1}x.\mathrm{ofLp})}{2}
\right).
\]
Its measure identity is
\[
\operatorname{Poll.sweep}S
=
\operatorname{volume}.\mathrm{withDensity}
\bigl(x\mapsto\operatorname{ENNReal.ofReal}
                     (\operatorname{lens}_0(S,x))\bigr).
\]
Consequently, with the source's real integral convention,
\[
\int f(x)\,d(\operatorname{Poll.sweep}S)(x)
=
\int \operatorname{lens}_0(S,x)f(x)\,d\operatorname{volume}(x).
\]

The proof of `Poll.sweep_pdf` first obtains the standard probability
density by the exact finite product of the one-dimensional normal
densities, then uses the complete invertible map with original
\(R=\operatorname{CFC.sqrt}S\):
\[
R^2=S,\qquad
\det R>0,\qquad
(\det R)^2=\det S,
\]
\[
R\,S^{-1}R=1,\qquad
\operatorname{dotProduct}(Rx,S^{-1}Rx)=\|x\|^2,
\]
\[
(\det R)^{-1}
=\exp(-\log\det R)
=\exp\left(-\frac12\log\det S\right).
\]
The absolute Jacobian is \((\det R)^{-1}\), and the power of
\(\sqrt{2\pi}\) remains exactly \(\#\iota\). This includes the empty index
type. No extra factorial, tree count, or boundary-volume power occurs.

For positive semidefinite covariance the probability and characteristic
function statements below still apply; the displayed density identity is
only asserted under positive definiteness.

Sources: `Gram.lean::{stand,erect,scale,form,plate,linearBill}`,
`Shutter.lean::{kernelA,driftM,μ,relating,shreds}`,
`Many.lean::{Body,sweep}`, `ResponsePrice.lean::dice`,
`Skyline.lean::{map_density,uniform_pdf,std_pdf,squared_space,sweep_pdf}`,
`Levan.lean::{lens₀,magnifies,recommends}`.

### 1.2 Actual positivity and its scope

Fix the source parameters \(L:\operatorname{Side}\),
\(W,\alpha,\mu,C:\mathbb R\),
\(Q:\operatorname{Target}G P\),
\(o:\operatorname{Target.Order}G W\), and
\(R:\operatorname{Rep}Gf\). The fixed-coat input used later is the actual
\[
H:\operatorname{Cash}(W,\alpha,\mu,L,Q,o,C,T,R),
\quad
X.x=\alpha,\quad X.\mathrm{width}=o.K,\quad X.\mathrm{manifest}.
\]
Applying \(H.\mathrm{laws.data.localP}\) to that actual forest,
coat, scale equality, width equality and manifest witness supplies
its \(\mathrm{sails.fullC}\) field:
\[
X.\mathrm{relating}>0.
\]

The direct `Shutter.lean::shoots` assembly chooses original constants
\[
r=\min(k,1),\qquad
\eta=P.\mathrm{top.width}/2,\qquad
Q=Y^2+1,
\]
after `Coat.charges` and `Coat.energized`. For fixed \(P,L,D\) with
\(D.\mathrm{Branches}(P.\mathrm{bind},G)\), they precede the eventual
scale and every \(c,f,S,T,F,X\). The later data must satisfy
\(X.x=x\), \(S.\mathrm{patch}=D\), \(S.\mathrm{patch.L}=L\),
\(\operatorname{Room}P S T x\), and \(X.\mathrm{manifest}\).
For those actual data, the all-period output includes
\[
\operatorname{Allow}
\bigl(X.\mathrm{plate},
      \operatorname{along}S,
      \operatorname{tubularPrice}G L,
      \eta,r,Q\bigr)
\]
and
\[
\operatorname{distPay}
(\eta,r,Q,\operatorname{tubularPrice}G L,X.B)
\le \frac{Q^{-1}}2.
\]
The source's inverse-difference estimate yields, for every whole native
vector \(v\),
\[
\operatorname{dotProduct}
(v,X.\mathrm{relating}\,v)
\ge
\frac{Q^{-1}}2\operatorname{dotProduct}(v,v).
\]
The lower bound is positive for nonzero \(v\), giving the actual positive
definite covariance.

Here the \(Q\) in `Shutter.lean::shoots` is its local real bound, not the
\(\operatorname{Target}\) object in the Cash sections. The upstream
`energized`, weighted inverse, and `charges` estimates remain named
analytic inputs; their entire proof trees are not reproduced in this unit.

## 2. Complete gauge transport, including the mean

Fix the original gauge \(z:\operatorname{Site}c\to G.\mathrm{El}\).
The source's \(\operatorname{pairs}Xz\) is a measurable equivalence of
the whole \(F.\mathrm{Slice}G\), multiplying each free link by the actual
block-constant gauge at its two endpoints. It preserves the full product
Haar measure:
\[
(\operatorname{pairs}Xz)_*(F.\mathrm{order}G)=F.\mathrm{order}G.
\]
The inverse uses the inverse gauge; no additional gauge choice is made.

The source distinguishes
\[
X.\mathrm{rinse}z
=\{X\ \mathrm{with}\ V=\operatorname{gauge}z(X.V)\}
\]
from the complete sector transport
\[
\operatorname{sluice}Xz
=(X.\mathrm{rinse}z).\mathrm{wrapY}
                   (\operatorname{pairs}Xz(X.Y)).
\]
Only the latter changes both the physical coarse field and the stored
fine Haar input.

The full orthogonal operator is the original
\[
\operatorname{sheen}Xz
=\operatorname{colorwise}(z\circ\operatorname{atEdge}S).
\]
Its whole-field action is
\[
\operatorname{sheen}Xz\,\operatorname{stand}u
=
\operatorname{stand}(\operatorname{spinRow}Sz\,u).
\]
Adjoint norm invariance, polarized on complete fields, gives
\[
(\operatorname{sheen}Xz)^{\mathsf T}
   \operatorname{sheen}Xz=1,\qquad
\operatorname{sheen}Xz
   (\operatorname{sheen}Xz)^{\mathsf T}=1.
\]

### 2.1 Whole Gram covariance

Under \(P.\mathrm{Funds}S T\), the exact row transformation is
\[
(\operatorname{sluice}Xz).\mathrm{form}\,
  \operatorname{colorwise}(z\circ\operatorname{atEdge}S)
=
\operatorname{colorwise}(z\circ\operatorname{root}S)\,
  X.\mathrm{form}.
\]
The row normalization \(\operatorname{scale}\) is the same on both sides.
The diagonal sleeping part commutes with the whole color action. Taking
the adjoint row identity and using both orthogonality identities gives
\[
(\operatorname{sluice}Xz).\mathrm{plate}\,
     \operatorname{sheen}Xz
=
\operatorname{sheen}Xz\,X.\mathrm{plate}.
\]

This equation includes every signed row, all colors, and the sleeping
identity contribution. The physical row covariance required here is the
actual one supplied by \(\operatorname{Funds.feeds}\).

### 2.2 Why each native inverse window transforms correctly

For `Hues.pad_rotates`, use precisely its original \(A,A'\) satisfying
\[
A'\operatorname{sheen}Xz=\operatorname{sheen}Xz\,A.
\]
Fix its native window \(w=X.\mathrm{shutter.take}\,j\). The definition
\[
i\in w
\ \Longleftrightarrow\
\exists x\in\operatorname{ends}S(i.1),\
\exists y\in\operatorname{ends}S(j.1),\
\operatorname{separation}(x,y)\le X.B
\]
depends on bonds and contains all their colors. Thus the source's full
color action has no matrix coupling between \(w\) and its complement.

Using the source's \(\operatorname{Batch.principal}w\), restriction of the
whole intertwining equation therefore preserves multiplication:
\[
\operatorname{Batch.principal}w(A')\,
 \operatorname{Batch.principal}w(\operatorname{sheen}Xz)
=
\operatorname{Batch.principal}w(\operatorname{sheen}Xz)\,
 \operatorname{Batch.principal}w(A).
\]
The same restriction of orthogonality gives
\[
\operatorname{Batch.principal}w
   ((\operatorname{sheen}Xz)^{\mathsf T})\,
\operatorname{Batch.principal}w(\operatorname{sheen}Xz)=1.
\]

The elementary source lemma `reverses` states, with its original
\(A,E,Z,D\),
\[
AE=EZ,\quad ED=1
\quad\Longrightarrow\quad A^{-1}E=EZ^{-1}.
\]
Its proof derives \(\det E\ne0\), writes \(A=EZE^{-1}\), and uses
\[
(EZE^{-1})^{-1}E
=EZ^{-1}E^{-1}E
=EZ^{-1}.
\]
For the source's total matrix inverse, this algebra is available even
before a separate positive-definiteness proof; it is not used to infer
invertibility of the physical matrix. Positivity was separately supplied
in §1.2.

Applying this identity on each complete native window, then using the
literal zero values outside its window, proves
\[
X.\mathrm{shutter.pad}(A')\,\operatorname{sheen}Xz
=
\operatorname{sheen}Xz\,X.\mathrm{shutter.pad}(A).
\]
This is `pad_rotates`; it is a full-matrix equality after assembling all
columns.

### 2.3 Covariance, linear term, and complete fluctuation

Substituting the actual plates yields
\[
(\operatorname{sluice}Xz).\mathrm{kernelA}\,
 \operatorname{sheen}Xz
=
\operatorname{sheen}Xz\,X.\mathrm{kernelA}.
\]
The transposed intertwining relation has the same whole orthogonal
operator, so
\[
\begin{aligned}
(\operatorname{sluice}Xz).\mathrm{relating}\,
 \operatorname{sheen}Xz
&=
\frac12
\left(
(\operatorname{sluice}Xz).\mathrm{kernelA}
+
(\operatorname{sluice}Xz).\mathrm{kernelA}^{\mathsf T}
\right)\operatorname{sheen}Xz\\
&=
\operatorname{sheen}Xz\,
\frac12\left(X.\mathrm{kernelA}
                +X.\mathrm{kernelA}^{\mathsf T}\right)\\
&=\operatorname{sheen}Xz\,X.\mathrm{relating}.
\end{aligned}
\]
Consequently,
\[
(\operatorname{sluice}Xz).\mathrm{relating}
=
\operatorname{sheen}Xz\,X.\mathrm{relating}\,
(\operatorname{sheen}Xz)^{\mathsf T}.
\]

With the additional actual
\(\operatorname{ShellAccess}S G X.x\,W\,X.\mathrm{width}\,C\),
the stored nonlinear input transforms as
\[
(\operatorname{sluice}Xz).\mathrm{input}
   (\operatorname{spinRow}Sz\,u)
=
\operatorname{gauge}
  (\operatorname{constantGauge}z\,S.\mathrm{ratio})
  (X.\mathrm{input}u).
\]
The complete signal, priced real paths, and linear term then satisfy
\[
\begin{aligned}
(\operatorname{sluice}Xz).\mathrm{signal}
  (\operatorname{spinRow}Sz\,u)
&=\operatorname{spinRow}Sz(X.\mathrm{signal}u),\\
(\operatorname{sluice}Xz).\mathrm{linearBill}
&=\operatorname{sheen}Xz\,X.\mathrm{linearBill},\\
(\operatorname{sluice}Xz).\mathrm{driftM}
&=-\,(\operatorname{sluice}Xz).\mathrm{kernelA}^{\mathsf T}
        \operatorname{sheen}Xz\,X.\mathrm{linearBill}\\
&=\operatorname{sheen}Xz\,X.\mathrm{driftM},\\
(\operatorname{sluice}Xz).\mu
&=\operatorname{spinRow}Sz(X.\mu).
\end{aligned}
\]

For the source's
\[
\operatorname{weep}Xz(w)
=\operatorname{WithLp.toLp}_2
   \bigl(\operatorname{sheen}Xz\,w.\mathrm{ofLp}\bigr),
\]
and arbitrary real \(\beta\), the complete fluctuation identity is
\[
(\operatorname{sluice}Xz).\mathrm{liftA}\,\beta
             (\operatorname{weep}Xz(w))
=
\operatorname{spinRow}Sz(X.\mathrm{liftA}\,\beta\,w).
\]
Both the mean and Gaussian part transform. This is the actual
`Hues.fullA`, not a centered-noise-only substitution.

Sources: `Rotation.lean::{shade_act,shade_pair,inverse_up,upside,
contract_step,sleepy_commute,rinse_invar}`,
`DriftG.lean::{reverses,toss,sheen,pad_rotates}`,
`Shower.lean::{pairs,sluice,drinking,liquid,banks,pockets,springs}`,
`AirG.lean::{plate_con,kernelCon,relatesG,bCon,slopeC,weep,fullA}`.

## 3. Exact probability transport and all four vertex branches

### 3.1 Full Gaussian change of variables

Assume the positive definite covariances supplied at the two actual
manifest coats. The source's `Hues.speeds` proves
\[
(\operatorname{weep}Xz)_*(X.\mathrm{dice})
=(\operatorname{sluice}Xz).\mathrm{dice}.
\]
It does so through characteristic functions on the entire finite
Euclidean carrier. Here the characteristic function and exponential are
complex-valued, with the real quadratic form embedded in \(\mathbb C\).
For every whole test vector \(u\),
\[
\operatorname{charFun}(X.\mathrm{dice})(u)
=
\exp\left(
-\frac12\operatorname{dotProduct}
  (u.\mathrm{ofLp},X.\mathrm{relating}\,u.\mathrm{ofLp})
\right).
\]
The exact covariance intertwining and orthogonality give
\[
\begin{aligned}
&\operatorname{dotProduct}\left(
 \operatorname{sheen}Xz\,u.\mathrm{ofLp},
 (\operatorname{sluice}Xz).\mathrm{relating}\,
       \operatorname{sheen}Xz\,u.\mathrm{ofLp}\right)\\
&\qquad=
\operatorname{dotProduct}
 (u.\mathrm{ofLp},X.\mathrm{relating}\,u.\mathrm{ofLp}).
\end{aligned}
\]
Every test vector is reached because the inverse of
\(\operatorname{weep}Xz\) is the whole transpose action. Characteristic
function uniqueness therefore gives the measure identity.

The density calculation gives the same normalization. With the source's
original \(A,H,Z\) satisfying \(AH=HZ\) and \(HH^{\mathsf T}=1\),
`Chintz.lean::vibrance` proves
\[
\det A=\det Z,\qquad A^{-1}H=HZ^{-1},
\]
\[
\operatorname{lens}_0(A,Hx)=\operatorname{lens}_0(Z,x).
\]
The complete Haar factor and Gaussian factor can consequently be
transported together:
\[
\begin{aligned}
&
\bigl((Y,w)\mapsto
(\operatorname{pairs}Xz(Y),\operatorname{weep}Xz(w))\bigr)_*
\bigl((F.\mathrm{order}G).\mathrm{prod}(X.\mathrm{dice})\bigr)\\
&\qquad=
(F.\mathrm{order}G).\mathrm{prod}
  ((\operatorname{sluice}Xz).\mathrm{dice}).
\end{aligned}
\]
No determinant or normalization is dropped.

### 3.2 Whole vertex covariance

Keep the same actual \(H\), \(X.x=\alpha\), \(X.\mathrm{width}=o.K\),
manifest coat, arbitrary \(l:\operatorname{Finset}\mathbb N\), and full
\(w:\operatorname{Air}fG\). For every original \(i:\operatorname{Head}S\),
\[
\begin{aligned}
&(\operatorname{sluice}Xz).\mathrm{vertex}\,
 R\,Q.\mathrm{table}\,W\,o.a\,l\,Q.\mathrm{halo}\,
 (\operatorname{weep}Xz(w))\,i\\
&\qquad=
X.\mathrm{vertex}\,
 R\,Q.\mathrm{table}\,W\,o.a\,l\,Q.\mathrm{halo}\,w\,i.
\end{aligned}
\]
The four literal branches are retained:

| Original branch | Actual factor retained | Direct equality used |
|---|---|---|
| \(A:\operatorname{Stores}S\) | \(\operatorname{Packets.connected}\) and complete \(X.\mathrm{Pack}\) | Same connectivity, seed predicate, complete steam exponent, enforced cutoff, contract order, tickets, and profiles |
| \(i:\mathbb N\) | The actual inherited forced factor \(X.\mathrm{bag}\) | \(\operatorname{Intake.cap.labels.forced.sym}\) on the complete gauged input, with the same cutoff product |
| \(i:\operatorname{LogIndex}cf\) | \(\exp(X.\mathrm{farLog}R\,o.a\,Q.\mathrm{table}\,w\,i)-1\) through \(X.\mathrm{raiseAir}\) | All inherited, short, and chain-log subbranches |
| \(i:\operatorname{WarningAt}cf\) | \(X.\mathrm{detect}\) | All five native panic channels and the additional air warning |

For the packet branch, `Cash.scours` keeps the exact common expression
\[
\begin{aligned}
&\operatorname{Contract.order}R\,l
      (\operatorname{vias}S A(300X.B))(X.\mathrm{input}u)\\
&\quad{}\times
 \operatorname{tickets}A(300X.B)(X.\mathrm{input}u)X.k\\
&\quad{}\times
 \operatorname{profiles}A X.\chi(300X.B)X.x W
        (X.\mathrm{input}u)X.k X.V.
\end{aligned}
\]
It proves equality of this whole product through the literal
\(\operatorname{rawStorm}\) product; it does not divide its factors.
The steam calculation retains the \(200X.B\), \(300X.B\), and
\(304X.B\) regions, every posted signed charge, every extracted mean
charge, the condensation sum, the full chart-Jacobian sum, and the same
enforcement product.

The chart identity uses the original \(\operatorname{LocalRatio}\):
\[
\text{Ñ}.J(\operatorname{skew}z\,u)
=\text{Ñ}.J(u)
\quad\text{when }u\in\operatorname{ball}(0,\text{Ñ}.\mathrm{radius}).
\]
It is not assumed globally outside its chart. The cutoff supplies the
required bound from
\[
0<aX.t,\qquad 4aX.t<\text{Ñ}.\mathrm{radius}.
\]
If the actual cutoff is zero, both complete factors are zero. Otherwise
its support lies strictly inside the chart. `Hues.keyship` derives the
Jacobian equality from the exact local Haar density, conjugation
invariance, and equality of integrals over every compact subset of the
chart.

The chain-log branch retains all five cases. For the original
\(i:\operatorname{Ledger}f3\), its first two terms are
\[
-\frac12\operatorname{ArmA}X.\mathrm{shutter}X.\mathrm{plate}i,\qquad
+\frac12\operatorname{ArmA}X.\mathrm{shutter}X.\mathrm{blank.plate}i.
\]
For the original \(i:\operatorname{Ledger}f1\), its third term is
\[
+\frac12\operatorname{ArmS}X.\mathrm{shutter}X.\mathrm{plate}i,
\]
and the actual \(X.\mathrm{qfirst}\) and \(X.\mathrm{chain}\).
For the closed native itineraries, `Hues.combo_respects` transports the
entire ordered product: intermediate color actions cancel in their
original order, leaving the endpoint actions. The trace cancels the
remaining equal endpoint actions. For a nonclosed itinerary the
source's check is zero on both sides. The interval integral of that trace
is exchanged only under the continuity supplied by the actual
\(\operatorname{Rotator}\) or later \(\operatorname{Hue}\) hypothesis.

For the five panic channels, `Hues.storm_g` uses respectively the
fine toll, coarse noise, predictor bond mass, frame site mass, and exact
contract coverage/flag predicate. The sixth warning keeps its actual
hot/occupancy and air-cutoff tests. No warning is replaced by its
probability or an averaged indicator.

### 3.3 Integrated Cash equality

The original full product is
\[
\begin{aligned}
X.\mathrm{attains}\,
 R\,\text{Ñ}\,W\,a\,l\,m\,s
={}&
\int X.\mathrm{body}\,
 R\,\text{Ñ}\,W\,a\,l\,m\,s\,i\\
&\hspace{12mm}
d\bigl((F.\mathrm{order}G).\mathrm{prod}(X.\mathrm{dice})\bigr)(i).
\end{aligned}
\]
With \(\text{Ñ}=Q.\mathrm{table}\), \(a=o.a\), and \(m=Q.\mathrm{halo}\),
`Cash.stemming` applies the complete product measure change from §3.1
and the full finite vertex product from §3.2. It obtains
\[
(X.\mathrm{rinse}z).\mathrm{attains}\,
 R\,Q.\mathrm{table}\,W\,o.a\,l\,Q.\mathrm{halo}\,s
=
X.\mathrm{attains}\,
 R\,Q.\mathrm{table}\,W\,o.a\,l\,Q.\mathrm{halo}\,s.
\]
The stored \(Y\) in \(\operatorname{rinse}\) disappears because the
definition of \(\operatorname{body}\) integrates \(\operatorname{wrapY}\)
over the complete Haar slice; it was not held fixed during the change of
variables.

The source's normalized finite tag average is
\[
\operatorname{likely}f
=(\#S.\mathrm{Choices})^{-1}\sum_{k:S.\mathrm{Choices}}f(k).
\]
Exact gauge invariance of flags preserves \(\operatorname{standsIn}\)
and the planting operation. Averaging the preceding equality yields
\[
H.\mathrm{emerging}(X.\mathrm{rinse}z)\,s
=
H.\mathrm{emerging}X\,s,
\]
\[
\operatorname{GaugeInvariant}
\bigl(V\mapsto H.\mathrm{emerging}
                  (\operatorname{vary}X V)\,s\bigr).
\]
These are fixed-forest, complete-field equalities. The separate
cross-forest comparison is next.

Sources: `AirG.lean::speeds`, `Chintz.lean::vibrance`,
`Hues.lean::{detects,skew,keyship}`,
`Choir.lean::{combo_respects,stamps_turn,commutes,porous,drip}`,
`CoatG.lean::{binding,mandate,ignition,influence,joinsD,price_halo}`,
`Rainbows.lean::{feed,singing,rainWorks}`,
`Symplex.lean::{storm_g,flags_g,inhalesG}`,
`Swirl.lean::{wind,scours}`,
`Glints.lean::{stemming,radiant,gauge_weight}`.

## 4. Cross-forest covariance: the actual 13B/15B/17B/25B argument

Fix the source's \(F,F':\operatorname{Forest}(S.\mathrm{ratio})\),
\(X:\operatorname{Coat}(T,F)\),
\(X':\operatorname{Coat}(T,F')\), center \(x:\operatorname{Site}c\),
and \(a:\mathbb N\). Its \(\operatorname{Tuft}X X' x a\) records:

- Equal scale, width, and \(\chi\).
- Equal seed-place membership within separation \(a\).
- Equal trunk membership and actual draped fine links at every fine bond
  whose parent address lies within separation \(a\).
- Equal complete coarse links in \(\operatorname{AgreeNear}\).
- Equal site tags and bond tags in the same region.

The actual \(\operatorname{Room}P S T X.x\) supplies
\[
100\le X.B,\qquad
4X.R+4+\operatorname{predReach}(S.\mathrm{patch})
\le X.B/100.
\]
No assertion about the two forests outside the declared region is used.

### 4.1 From physical rows to the whole plate row

`Tuft.reports` treats the actual hot and dormant branches separately.
The hot branch retains the complete fluctuation and replica. The
dormant branch retains the actual draped link and its cutoff logarithm.
It requires
\[
\operatorname{distAt}S p x+1+10X.B\le a.
\]
`Tuft.predicts` uses both site tags and the bond tag, with the actual
predictor reach.

At a priced row root, the complete \(\operatorname{realPath}\),
\(\operatorname{priced}0\), and \(\operatorname{motion}\) agree under
\(12X.B\le a\). At an arbitrary fine-bond root \(x=\operatorname{along}S p\),
the \(13X.B\) region separates the two possibilities in the Gram product:

1. If its signed row root lies within \(X.B/4\), the same complete row
   function agrees for every whole-field argument.
2. If it lies farther away, the actual finite-range row stencil
   \(\operatorname{plume}\) is zero at the fixed native bond on both
   sides.

The entire Gram sum and the sleeping term therefore agree:
\[
X.\mathrm{plate}\,p\,q=X'.\mathrm{plate}\,p\,q
\quad\text{for every native }q,
\]
\[
X.\mathrm{linearBill}\,p=X'.\mathrm{linearBill}\,p.
\]
These are whole-row identities of the source operator; the proof keeps
every row that can contribute.

### 4.2 The 15B window inverse and the 17B symmetrization

At \(x=\operatorname{along}S q\), every native \(u\) in
\(X.\mathrm{shutter.take}\,q\) obeys
\[
\operatorname{separation}(x,\operatorname{along}S u)\le X.B+2.
\]
Since \(X.B\ge100\),
\[
(X.B+2)+13X.B
=14X.B+2
\le15X.B.
\]
Thus a \(15X.B\) tuft supplies equality of the **whole principal
matrices** in this window:
\[
X.\mathrm{shutter.principal}
       (\operatorname{glide}(X.\mathrm{plate},s))\,q
=
X'.\mathrm{shutter.principal}
       (\operatorname{glide}(X'.\mathrm{plate},s))\,q
\qquad(s\in\mathbb R).
\]
Their inverse matrices agree, and both padded columns are zero outside
the same geometric window:
\[
X.\mathrm{shutter.pad}
       (\operatorname{glide}(X.\mathrm{plate},s))\,i\,q
=
X'.\mathrm{shutter.pad}
       (\operatorname{glide}(X'.\mathrm{plate},s))\,i\,q
\qquad(\text{every }i).
\]
At \(s=1\), this is the complete \(q\)-column equality of
\(\operatorname{kernelA}\).

The covariance also contains its transpose. For an \(i\) with
\(\operatorname{separation}(x,\operatorname{along}S i)\le X.B+2\),
\[
(X.B+2)+15X.B
=16X.B+2
\le17X.B
\]
supplies the needed inverse window centered at \(i\). For a farther \(i\),
the native \(\operatorname{thin}\) statement sets both transposed entries
to zero. Hence
\[
X.\mathrm{relating}\,i\,q=X'.\mathrm{relating}\,i\,q
\quad\text{for every }i
\]
under a \(17X.B\) tuft at \(q\).

The same support argument, using the complete linear bill and the
transpose of \(\operatorname{kernelA}\), gives
\[
X.\mathrm{driftM}\,q=X'.\mathrm{driftM}\,q.
\]
For \(\operatorname{shreds}\) and the gliding error, the nonzero
intermediate entries remain in the same \(X.B+2\) window; the original
\(\operatorname{plateL}\) equality applies there. The source derives
\(\operatorname{scrapsL}\), \(\operatorname{glideL}\), and equality of the
full local trace integral \(\operatorname{condensation}\) from this same
geometry.

### 4.3 Exact Crop and Clump meanings

For a complete coarse support \(Z:\operatorname{Support}c\),
\(\operatorname{Crop}X X' Z\) replaces the regional inequalities by
membership in \(Z\), while retaining all eight kinds of actual data
listed at the start of this section. In particular its \(\operatorname{wood}\)
contains both trunk membership and draped-link equality.

The original
\[
\operatorname{Cleanroom}Z\,b\,o
\quad\Longleftrightarrow\quad
\forall i:\operatorname{Site}c,\
\operatorname{separation}(o,i)\le b\Rightarrow i\in Z
\]
defines
\[
\operatorname{podium}S G Z B
=
\{p:\operatorname{Tubular}fG:
 \operatorname{Cleanroom}Z(25B)(\operatorname{along}S p)\}.
\]
It contains all colors at each admissible bond.

\(\operatorname{Crop.social}\) turns
\(\operatorname{Cleanroom}Z(a+1)x\) into the actual \(a\)-tuft. The
additional \(1\) supplies the second endpoint of the coarse link.
For \(p\in\operatorname{podium}S G Z X.B\),
\[
17X.B+1\le25X.B,
\]
so \(\operatorname{Crop.same_cov}\) obtains
\[
X.\mathrm{relating}\,q\,p=X'.\mathrm{relating}\,q\,p
\qquad\text{for every whole native }q.
\]

The source's
\[
\operatorname{Clump}X X' Z\,w\,v\,k\,k'\,R
\]
adds two exact conditions:

\[
w(p)=v(p)
\quad(p\in\operatorname{podium}S G Z X.B),
\]
\[
i\in\operatorname{Contract.covered}Rk
\ \Longleftrightarrow\
i\in\operatorname{Contract.covered}Rk'
\quad\text{when }S.\mathrm{ratio.parent}(i)\in Z.
\]
The second is needed for the literal forced coverage tests. It cannot be
replaced by equality of supports or a probability bound.

Sources: physical
`Sward/Zone.lean::{Tuft,tune_down,reports,predicts,patrol}`,
`Sward/ColumnL.lean::{real,billing,motionL,coupling,plateL,billL}`,
`Sward/Lodge.lean::{inverse_w,changeL,cL,driftL,scrapsL,glideL,
joints,condensates}`,
`Sward/Hood.lean::{Crop,Clump,Crop.social,Crop.same_cov}`;
analytic `Hood.lean::{Cleanroom,podium}`,
`Windows.lean::{Window,principal,pad,thin,frames}`.

## 5. Complete vertex equality across two actual forests

Assume the exact
\(\operatorname{Clump}X X' Z\,w\,v\,k\,k'\,R\),
\(\operatorname{Room}P S T X.x\), and
\(\operatorname{Intake}P T X.x R\) of Section 4. For
\(l:\mathbb N\) with \(500\le l\) and \(i:\operatorname{Head}S\), assume
\[
\operatorname{Mixed.foot}S\,l\,X.B
       (\operatorname{footprints}T R\,l\,X.B)\,i\subseteq Z.
\]
Then \(\operatorname{Clump.complete}\) proves, for every real \(a,W\)
and the original \(\text{Ñ}:\operatorname{ChartRatio}G\),
\[
X.\operatorname{vertex}R\,\text{Ñ}\,W\,a\,k\,l\,w\,i
=
X'.\operatorname{vertex}R\,\text{Ñ}\,W\,a\,k'\,l\,v\,i.
\]
This equality uses the entire native four-branch alphabet.

### 5.1 Packet, its conditional existence, and its normalization

For \(A:\operatorname{Stores}S\), the packet branch is exactly
\[
\begin{cases}
X.\operatorname{Pack}R\,\text{Ñ}\,k\,W\,a\,A
                   (X.\operatorname{liftA}R.\beta\,w),
 &\operatorname{Packets.connected}S\,l\,X.B\,A,\\
0,&\text{otherwise}.
\end{cases}
\]
The same \(A\), connectivity test and \(X.B=X'.B\) are retained.
The footprint premise gives
\(A.\operatorname{dome}(500X.B)\subseteq Z\).

For a point in \(A.\operatorname{dome}d\) with \(d\le400X.B\),
the source's \(\operatorname{expands}\) gives the whole
\(50X.B\) cleanroom: the furthest required point is within
\[
400X.B+50X.B\le500X.B.
\]
The proof then retains all packet ingredients.

- \(\operatorname{checks}\) compares the actual seed membership in
  \(A.\operatorname{place}\) and every coarse flag in the
  \(300X.B\) dome. It proves the literal equivalence
  \(X.\operatorname{existSeeds}A\,300
   \Longleftrightarrow X'.\operatorname{existSeeds}A\,300\).
- \(\operatorname{surf}\) compares the full finite product of compulsory
  \(\operatorname{rawStorm}\) factors. For a mandatory factor, an actual
  intersection witness with the \(300X.B\) dome places its entire warning
  read in the cleanroom. For a nonmandatory factor, both factors are the
  constant \(1\). No factor is divided out.
- \(\operatorname{rowWorks}\) compares the complete debit, light quadratic
  expression and extracted mean for each signed row. The full
  \(\operatorname{assigned}\) sum on the \(200X.B\) posted set and the
  signed average \(\operatorname{far\_bills}\) therefore agree.
- \(\operatorname{boxes}\) gives equality of every
  \(\operatorname{condensation}\) in the \(200X.B\) visit set.
  \(\operatorname{vale}\) and \(\operatorname{passes}\) compare every
  chart term and its full plaza in the \(304X.B\) dome.
- The native free-link set in the steam normalization is exactly the same:
  \[
  \{i\in\operatorname{visit}A(10X.B):i\notin F.\operatorname{trunks}\}
  =
  \{i\in\operatorname{visit}A(10X.B):i\notin F'.\operatorname{trunks}\}.
  \]
  The proof uses \(\operatorname{wood}\) and
  \(10X.B+1\le500X.B\); it does not discard this cardinality term.

Thus \(\operatorname{turbine}\) proves equality of the complete
\(\operatorname{steamLog}\). The source then combines that equality,
the compulsory product, the exact
\(\operatorname{Contract.order}\) factors and the full enforcement mask
to obtain \(\operatorname{papyrus}\):
\[
\begin{aligned}
&X.\operatorname{Pack}R\,\text{Ñ}\,k\,W\,a\,A
       (X.\operatorname{liftA}R.\beta\,w)\\
&\qquad=
X'.\operatorname{Pack}R\,\text{Ñ}\,k'\,W\,a\,A
       (X'.\operatorname{liftA}R.\beta\,v).
\end{aligned}
\]
If seed existence fails, both actual packets are zero.

### 5.2 Inherited forced factors, logarithmic factors, and warnings

For an inherited forced index \(i:\mathbb N\), the source uses the
entire enlarged inspected support:
\[
\operatorname{forcedFoot}S.\operatorname{ratio}\,l\,X.B\,R\,i
\subseteq Z.
\]
The full fields \(X.\operatorname{input}(X.\operatorname{liftA}R.\beta w)\)
and \(X'.\operatorname{input}(X'.\operatorname{liftA}R.\beta v)\)
agree on that required support. The original
\(\operatorname{UsesFinal.allReads}\) hypothesis and equality of the
entire enforcement test give
\[
X.\operatorname{bag}R\,a\,(X.\operatorname{liftA}R.\beta w)\,i
=
X'.\operatorname{bag}R\,a\,(X'.\operatorname{liftA}R.\beta v)\,i.
\]

For the \(\operatorname{raiseAir}\) branch, equality is established
before applying \(z\mapsto\exp z-1\). Its three native cases remain:

1. The six \(\operatorname{LogLetter}\) cases use
   \(\operatorname{province}\). These are the complete regular
   activity, three actual inherited atom families, the fine pair and
   the coarse pair, with their original signs and coupling factors.
   Signed footprints are transported by the actual affine action.
   In the pair cases the original threshold condition implies
   \(t+2\le X.B\); that bound retains the whole finite path read.
2. The three short cases use \(\operatorname{minuteL}\):
   the speck term, undercurrent term and solo term. The full chart,
   local trace and aperture data are retained.
3. The five fuel cases use \(\operatorname{fuelL}\):
   \(-\operatorname{ArmA}/2\), the blank-field
   \(+\operatorname{ArmA}/2\), \(+\operatorname{ArmS}/2\),
   \(\operatorname{qfirst}\), and the chain term.
   The ordered complete matrix products and endpoint fields are
   preserved.

The remaining \(\operatorname{WarningAt}\) branch uses
\(\operatorname{warning}\). It retains all five native panic channels
and the air warning. In particular, the predictor and frame branches
use their actual tags; the coverage branch uses the exact
\(\operatorname{Contract.covered}\) equivalence in \(\operatorname{Clump}\).

The source's \(\operatorname{term}\) is the complete finite product:
\[
X.\operatorname{term}R\,\text{Ñ}\,W\,a\,k\,l\,w\,s
=
\prod_{i\in s}
 X.\operatorname{vertex}R\,\text{Ñ}\,W\,a\,k\,l\,w\,i.
\]
Every factor reads the same complete field. Equality follows by the finite
product rule once every footprint is contained in \(Z\). There is no
factorial or expectation factorization at this stage.

Sources: physical
`Sward/Nooks.lean::{boxes,intake,targeting,rowWorks,minuteL}`,
`Sward/Coven.lean::{marksHere,marksOut,ushers,mayorL,warning}`,
`Sward/Homebound.lean::{minable,starA,starS,arches,hats,cable,fuelL}`,
`Sward/Wanton.lean::{expands,surf,checks,turbine,papyrus}`,
`Sward/Verge.lean::{inherits,turnU,turnV,province,baggage,complete}`;
analytic `Batch.lean::{Head,Molecule,vertex,term,body}`.

## 6. Native Gaussian marginals and the exact common-reference comparison

### 6.1 The finite-body law

For a finite source index set \(i\), the existing maps in
`Pond.lean` are \(\operatorname{swim}i\) and
\(\operatorname{spill}i\), with
\[
\operatorname{swim}i(\operatorname{spill}i\,z)=z.
\]
They are auxiliary finite-body maps in the measure proof; the physical
carrier and fields remain those of Sections 1–5. The original matrix
\(\operatorname{circuit}i A\) is the complete native principal matrix
on \(i\), and
\[
\operatorname{arch}i A
=\operatorname{Poll.sweep}(\operatorname{circuit}i A).
\]

For a positive semidefinite \(A\), \(\operatorname{Pond.orbit}\)
proves the exact pushforward identity
\[
(\operatorname{Poll.sweep}A).\operatorname{map}(\operatorname{swim}i)
=\operatorname{arch}i A.
\]
The proof uses the entire characteristic function, with
\[
\begin{aligned}
\operatorname{charFun}
 \bigl((\operatorname{Poll.sweep}A).\operatorname{map}
                     (\operatorname{swim}i)\bigr)(t)
&=\operatorname{charFun}(\operatorname{Poll.sweep}A)
                                  (\operatorname{spill}i\,t)\\
&=\exp\left(
-\frac12\operatorname{dotProduct}\bigl(
(\operatorname{spill}i\,t).\mathrm{ofLp},
A(\operatorname{spill}i\,t).\mathrm{ofLp}\bigr)\right)\\
&=\exp\left(
-\frac12\operatorname{dotProduct}
 \bigl(t.\mathrm{ofLp},(\operatorname{circuit}i A)t.\mathrm{ofLp}\bigr)
\right).
\end{aligned}
\]
Here \(\operatorname{charFun}\) and \(\exp\) are complex-valued;
the displayed real quadratic forms are embedded in \(\mathbb C\).
The identity holds also when the principal matrix is singular.

The two-body statement \(\operatorname{subdivision}\) has the exact
additional premise
\[
\forall a\in i\ \forall b\in j,\qquad A(a,b)=0.
\]
With the source's
\(u=\operatorname{spill}i\,t.1\) and
\(v=\operatorname{spill}j\,t.2\), symmetry gives both cross terms zero:
\[
\begin{aligned}
\operatorname{dotProduct}(u+v,A(u+v))
&=\operatorname{dotProduct}(u,Au)
 +\operatorname{dotProduct}(u,Av)\\
&\quad+\operatorname{dotProduct}(v,Au)
 +\operatorname{dotProduct}(v,Av)\\
&=\operatorname{dotProduct}(u,Au)
 +\operatorname{dotProduct}(v,Av).
\end{aligned}
\]
Consequently the joint law is exactly
\[
(\operatorname{Poll.sweep}A).\operatorname{map}
   (z\mapsto(\operatorname{swim}i\,z,\operatorname{swim}j\,z))
=
(\operatorname{arch}i A).\operatorname{prod}(\operatorname{arch}j A).
\]
Disjointness of \(i\) and \(j\) alone is not its hypothesis.

For the source's \(\operatorname{confined}m f\),
\[
\forall u,v,\quad m(u)=m(v)\Longrightarrow f(u)=f(v),
\]
measurability, a measurable right inverse and measure preservation yield
\(\operatorname{gathered}\). Applied here,
\[
\int f(w)\,d(\operatorname{Poll.sweep}A)(w)
=
\int f(\operatorname{spill}i\,z)\,d(\operatorname{arch}i A)(z).
\]
The finite-family \(\operatorname{island}\) theorem inducts on the
actual finite index set, taking its full union at each step. It requires
the full cross-covariance vanishing premise for every distinct pair
and confinement of every factor. Its conclusion is an exact finite product
identity with no additional normalization or factorial.

### 6.2 Pulling both actual forest measures to one full Haar reference

Fix
\[
Q:\operatorname{Target}G P,\quad
o:\operatorname{Target.Order}G W,\quad
H:\operatorname{Cash}W\,\alpha\,\mu\,L\,Q\,o\,C\,T\,R,
\]
and \(X:\operatorname{Coat}T F\),
\(Y:\operatorname{Coat}T F'\), with
\[
X.x=Y.x=\alpha,\qquad X.\mathrm{width}=Y.\mathrm{width}=o.K,\qquad
X.V=Y.V,\qquad X.\chi=Y.\chi.
\]
For \(s:\operatorname{Molecule}S\), assume
\[
\forall i:\operatorname{Site}f,\quad
S.\mathrm{ratio.parent}(i)
\in\operatorname{ground}R T Q.\mathrm{halo}
                  (\operatorname{radiusB}\alpha)s
\Longrightarrow F.\mathrm{up}(i)=F'.\mathrm{up}(i).
\]
This is equality of actual parent-block forest choices on the complete
ground of \(s\).

\(\operatorname{sway}\) proves equality of trunk membership there using
the literal \(\operatorname{Step.used}\) edge, including its negative
branch and the source parent identity at a seam. For the original
\[
\operatorname{bridge}F\,U:\ F.\operatorname{Slice}G,
\]
the map simply reads the free links of the complete
\(U:\operatorname{Config}Gf\). The full probability product
\(\operatorname{prior}Gf\) gives
\[
(\operatorname{prior}Gf).\operatorname{map}(\operatorname{bridge}F)
=F.\operatorname{order}G.
\]
\(\operatorname{reserve}\) proves this through the exact native
bijection between all links and the pair of trunk/free-link coordinates.
The integrated trunk factor is \(1\) because every Haar factor is a
probability measure.

For every required fine bond,
\[
\begin{aligned}
p\in F.\mathrm{trunks}
&\Longleftrightarrow p\in F'.\mathrm{trunks},\\
F.\mathrm{drape}(\operatorname{bridge}F\,U)(p)
&=F'.\mathrm{drape}(\operatorname{bridge}F'\,U)(p).
\end{aligned}
\]
On a trunk both draped fields equal the identity. Off a trunk both read
the same full \(U(p)\). This is \(\operatorname{foreclose}\).

Assume in addition
\[
X.\mathrm{seeds}=Y.\mathrm{seeds},\qquad X.k=Y.k,\qquad
X.\mathrm{manifest},\quad Y.\mathrm{manifest},
\]
and fix the complete finite coverage set \(l:\operatorname{Finset}\mathbb N\).
The actual absolute-integrability statement
\(H.\operatorname{integrated}\) first justifies the two iterated
Haar/Gaussian integrals. Pull both Haar integrals back to
\(\operatorname{prior}Gf\). For each fixed complete \(U\), the source sets
\[
\begin{aligned}
I&=\operatorname{podium}S G(H.\mathrm{unionP}s)X.B,\\
X'&=X.\operatorname{wrapY}(\operatorname{bridge}F\,U),\\
Y'&=Y.\operatorname{wrapY}(\operatorname{bridge}F'\,U),\\
g(w)&=X'.\operatorname{term}R Q.\mathrm{table}\,W\,o.a\,l\,Q.\mathrm{halo}\,w\,s,\\
y(w)&=Y'.\operatorname{term}R Q.\mathrm{table}\,W\,o.a\,l\,Q.\mathrm{halo}\,w\,s.
\end{aligned}
\]
These are the source's local bindings. The covariance does not depend on
the Haar slice being integrated.

The complete \(\operatorname{Crop}\) follows from
\(\operatorname{foreclose}\), the same coarse field, tags and seeds.
If \(\operatorname{swim}I\,p=\operatorname{swim}I\,q\),
the corresponding \(\operatorname{Clump}\) has the same full coverage
set \(l\), so Section 5 gives
\[
g(p)=y(q).
\]
In particular both functions are confined to the same native finite body.
Moreover \(\operatorname{Crop.same\_cov}\) gives exactly
\[
\operatorname{circuit}I(X.\mathrm{relating})
=
\operatorname{circuit}I(Y.\mathrm{relating}).
\]
Both full covariances are positive definite by the actual
\(H.\mathrm{laws.data.localP}\) receipt. Thus both finite-body laws
are the same probability measure and
\[
\begin{aligned}
\int g(w)\,dX.\mathrm{dice}(w)
&=\int g(\operatorname{spill}I\,z)\,
            d(\operatorname{arch}I(X.\mathrm{relating}))(z)\\
&=\int y(\operatorname{spill}I\,z)\,
            d(\operatorname{arch}I(X.\mathrm{relating}))(z)\\
&=\int y(w)\,dY.\mathrm{dice}(w).
\end{aligned}
\]
After integration over the same complete \(U\), this is
\(\operatorname{Travels.paths}\):
\[
X.\operatorname{attains}R Q.\mathrm{table}\,W\,o.a\,l\,Q.\mathrm{halo}\,s
=
Y.\operatorname{attains}R Q.\mathrm{table}\,W\,o.a\,l\,Q.\mathrm{halo}\,s.
\]
It does not assert equality of the two global covariance matrices.

The source next performs the complete normalized tag average
\(\operatorname{tagLikely}\), then applies it to the actual
\(\operatorname{planted}\) coats. The result is the exact equality of
\(\operatorname{amountP}\), followed by equality of
\(\operatorname{proceedsA}\), since the full
\(\operatorname{standsIn}\) test is unchanged.

### 6.3 Where actual finite-product factorization is justified

In \(\operatorname{Cash.rides}\), fix one coat \(X\), one full finite
coverage set \(l\), and \(V:\operatorname{Finset}(\operatorname{Molecule}S)\).
The hypotheses include both
\[
V\text{ is pairwise disjoint under }H.\operatorname{unionP},
\qquad
V\text{ is pairwise disjoint under the identity}.
\]
The second permits the complete finite-product identity for
\(V.\operatorname{biUnion}\mathrm{id}\).

For fixed Haar slice \(Y\), each complete molecule body is confined to
\[
\operatorname{podium}S G(H.\operatorname{unionP}i)X.B.
\]
If a cross-covariance entry between two such bodies were nonzero,
\(\operatorname{shutter.width}\) would put the two corresponding
coarse bond sites within \(X.B+2\). Since \(X.B\ge100\),
\[
X.B+2\le25X.B.
\]
The first cleanroom would then put the second bond site in the first
support, while its own cleanroom puts it in the second support. This
contradicts the stated support disjointness. Thus the exact
\(\operatorname{island}\) hypothesis is supplied.

After the Gaussian product identity, the remaining Haar factors depend
only on the free links with
\[
p\in F.\mathrm{Free},\qquad
\operatorname{atEdge}S p\in H.\mathrm{unionP}i.
\]
These finite coordinate sets are disjoint. The source's
\(\operatorname{marched}\) theorem applies to the complete product Haar
measure. It gives
\[
\begin{aligned}
&X.\operatorname{attains}R Q.\mathrm{table}\,W\,o.a\,l\,Q.\mathrm{halo}
              (V.\operatorname{biUnion}\mathrm{id})\\
&\qquad=
\prod_{p\in V}
X.\operatorname{attains}R Q.\mathrm{table}\,W\,o.a\,l\,Q.\mathrm{halo}\,p.
\end{aligned}
\]

Finally, \(\operatorname{red\_carpet}\) retains all choices in
\(S.\mathrm{Choices}=S.\mathrm{SitesChoice}\times S.\mathrm{BondChoice}\).
The native average is
\[
\operatorname{likely}f=(\#\iota)^{-1}\sum_{i:\iota}f(i).
\]
The product-type cardinality gives
\[
\operatorname{likely}_{S.\mathrm{Choices}} f
=
\operatorname{likely}_{S.\mathrm{SitesChoice}}
 \left(k\mapsto
 \operatorname{likely}_{S.\mathrm{BondChoice}}
     (p\mapsto f(k,p))\right).
\]
For bond tags, locality is at every bond whose first endpoint is in
\(H.\mathrm{unionP}i\); for site tags it is at every site in that
same complete support. \(\operatorname{jurisdictions}\) applies to each
disjoint family in turn. All unused tag cardinalities cancel against
their own probability normalization. The result is
\[
\begin{aligned}
&X.\operatorname{levelMean}R Q.\mathrm{table}\,W\,o.a\,l\,Q.\mathrm{halo}
              (V.\operatorname{biUnion}\mathrm{id})\\
&\qquad=
\prod_{p\in V}
X.\operatorname{levelMean}R Q.\mathrm{table}\,W\,o.a\,l\,Q.\mathrm{halo}\,p.
\end{aligned}
\]
These hypotheses are separate from the joint catastrophe probability
bound for an arbitrary warning set; the latter does not assert warning
independence.

Sources: analytic `Pond.lean::{swim,spill,settled,circuit,arch,orbit,subdivision}`,
`Ford.lean::{confined,reception,gathered,indexed_prod,island}`,
`Threads.lean::{marched,choice_kernel,jurisdictions}`,
`Fairground.lean::{rides,red_carpet}`; physical
`Sward/Garden.lean::{sway_one,sway,bridge,reserve,foreclose,paths,tagLikely,junction,sails}`.

## 7. The exact numerical renewal certificate

### 7.1 Actual scalar quote and every constant

The original \(\operatorname{Target}G P\) has
\[
Q.\varepsilon>0,\quad Q.\delta>0,\quad Q.\exp\ge0,\quad
-\frac12<Q.\mathrm{rate}<0,\quad Q.\mathrm{halo}\ge500,
\]
with its stated chart and support/width grants. For fixed \(L,\mu,\beta,x,C\),
\[
\begin{aligned}
Q.\operatorname{costs}L\,\mu\,\beta\,x\,C
={}&\operatorname{Buy.quote}G L\,\mu\,\frac12\,
 Q.\exp\,Q.\varepsilon\,Q.\delta\,\beta\,x\\
&\qquad 1\ 0\
 \bigl(C(\operatorname{Delay.bill}G L x)^5\bigr)\
 \bigl((\operatorname{betaF}G x L)^{Q.\mathrm{rate}}\bigr).
\end{aligned}
\]
The three arguments after \(x\) are the actual cap \(1\), extra-seed
price \(0\), and spend-seed price \(C(\operatorname{Delay.bill}G L x)^5\).
The final argument is the optional-hit price.

The original \(\operatorname{hatWin}\) is
\[
\operatorname{hatWin}G L\,\mu\,u\,x
=\mu u(\operatorname{fineMonitor}G L x)^2.
\]
Therefore this quote has exactly
\[
\begin{aligned}
\mathrm{markSeed}
&=\operatorname{hatWin}G L\,(\mu/2)\,(1/2)\,x
 =\frac{\mu}{4}(\operatorname{fineMonitor}G L x)^2,\\
\mathrm{rootHit}
&=\exp\left(-\frac{\mu}{16}
                    (\operatorname{fineMonitor}G L x)^2\right)
  +(\operatorname{betaF}G x L)^{Q.\mathrm{rate}},\\
\mathrm{reservePoly}&=Q.\varepsilon,\qquad q=\frac12.
\end{aligned}
\]
The native gain, packet ratio and spend remain in the full
\(\operatorname{Costs}\); the ceiling below depends on the displayed
mark and root prices and the polynomial reserve.

For \(m,k,r:\mathbb N\) and \(t:\mathbb R\), the source defines
\[
\begin{aligned}
\operatorname{polyPrice}(\varepsilon,k)
&=(\varepsilon^{-1})^k k!\exp\varepsilon,\\
\operatorname{extract}(\varepsilon,k,t,u)
&=(\varepsilon^{-1})^k k!\exp\varepsilon
                         \exp(-\varepsilon t-u),\\
\operatorname{treeYield}(\gamma,q,m)
&=\gamma q^m(1-q)^{-1}.
\end{aligned}
\]
Since \((1-\frac12)^{-1}=2\), their complete substitution gives
\[
\begin{aligned}
Q.\operatorname{quantum}L\,\mu\,x\,m\,k\,r\,t
={}&2(Q.\varepsilon^{-1})^k k!
 \exp\left(Q.\varepsilon-Q.\varepsilon t
        -\frac{\mu r}{4}(\operatorname{fineMonitor}G L x)^2\right)
 \left(\frac12\right)^m\\
&\quad\cdot
\left[
\exp\left(-\frac{\mu}{16}
                    (\operatorname{fineMonitor}G L x)^2\right)
+(\operatorname{betaF}G x L)^{Q.\mathrm{rate}}
\right].
\end{aligned}
\]
This is equality, with all factorials, marks and exponential reserves.
The original \(\operatorname{quantum\_form}\) is the immediate identity
\[
\begin{aligned}
&Q.\operatorname{quantum}L\,\mu\,x\,m\,k\,r\,t\\
&\qquad=
Q.\operatorname{quantum}L\,\mu\,x\,m\,k\,0\,t
\exp\left(-\frac{\mu r}{4}
                    (\operatorname{fineMonitor}G L x)^2\right).
\end{aligned}
\]
The complete definitions of \(\operatorname{overture}\) and
\(\operatorname{mergeScale}\) are consequently
\[
\begin{aligned}
Q.\operatorname{overture}L\,\mu\,x\,k
={}&2(Q.\varepsilon^{-1})^k k!\exp(Q.\varepsilon)\\
&\quad\cdot\left[
\exp\left(-\frac{\mu}{16}
                    (\operatorname{fineMonitor}G L x)^2\right)
+(\operatorname{betaF}G x L)^{Q.\mathrm{rate}}\right],\\
Q.\operatorname{mergeScale}L\,\mu\,x\,k
={}&40(Q.\varepsilon^{-1})^k k!\exp(Q.\varepsilon)\\
&\quad\cdot\left[
\exp\left(-\frac{\mu}{16}
                    (\operatorname{fineMonitor}G L x)^2\right)
+(\operatorname{betaF}G x L)^{Q.\mathrm{rate}}\right].
\end{aligned}
\]
The factor \(40\) is the source's \(20\) times the geometric-tail factor \(2\).

### 7.2 The actual entry weights and the forced-mark payment

Fix the same \(H:\operatorname{Cash}W\alpha\mu L Q o C T R\).
The complete footprints, not just the packet places, define
\[
H.\operatorname{unionP}s=\bigcup_{i\in s}H.\operatorname{supportP}i.
\]
The source's two species are literally
\[
\begin{aligned}
H.\operatorname{ThinP}
&=\{s:\operatorname{Molecule}S:
  (H.\operatorname{unionP}s).\operatorname{Nonempty}
  \ \land\ (\operatorname{roster}s).\operatorname{flags}=\varnothing\},\\
H.\operatorname{ThickP}
&=\{s:\operatorname{Molecule}S:
  (H.\operatorname{unionP}s).\operatorname{Nonempty}
  \ \land\ (\operatorname{roster}s).\operatorname{flags}.\operatorname{Nonempty}\}.
\end{aligned}
\]
Both nonempty-support predicates remain.

The exact positive majorant is
\[
H.\operatorname{ours}m\,k\,r\,t\,s
=
\begin{cases}
\displaystyle
  \left(\prod_{i\in s}H.\operatorname{text}i\right)
  (1+H.\operatorname{shapeW}s)^k,
 &H.\operatorname{ticketsP}m\,r\,t\,s,\\
0,&\text{otherwise}.
\end{cases}
\]
The ticket is the original \(\operatorname{Mixed.Allowed}\) predicate:
it retains the actual connected family and the stated lower bounds on its
cardinality, marks and full shape. \(\operatorname{charged}\) is the
actual all-hit budget from \(\operatorname{Mixed.mixed\_hit}\).

For \(X.x=\alpha\), \(X.\mathrm{width}=o.K\), the complete entry/deposit
bounds are
\[
\begin{aligned}
\|H.\operatorname{entries}X i\|
 (1+H.\operatorname{shapeW}i.\mathrm{val})^k
&\le H.\operatorname{thinPay}k\,i,
 &&i:H.\operatorname{ThinP},\\
\|H.\operatorname{deposits}X i\|
 (1+H.\operatorname{shapeW}i.\mathrm{val})^k
&\le H.\operatorname{broadPay}k\,i,
 &&i:H.\operatorname{ThickP},
\end{aligned}
\]
where
\[
H.\operatorname{thinPay}k\,i
 =H.\operatorname{ours}0\,k\,0\,0\,i.\mathrm{val},\qquad
H.\operatorname{broadPay}k\,i
 =H.\operatorname{ours}0\,k\,1\,0\,i.\mathrm{val}.
\]
The forced species receives one mark because the source proves
\(\operatorname{forced\_cost}\):
a nonempty roster flag set implies at least one actual packet seed.
This is a statement about the native roster and packet incidence, not a
replacement assumption on every inherited forced activity.

\(\operatorname{Cash.unitQ}\) uses the absolute integral of the
complete body under the same probability product. Its finite tag sum
is divided by the full tag cardinality, so no volume or tag factor is lost.
\(\operatorname{anyF}\), \(\operatorname{pick}\) and then
\(\operatorname{coinPay}\) give the displayed two bounds.
Since \(H.\operatorname{shapeW}s\ge0\),
\[
1\le(1+H.\operatorname{shapeW}s)^k,
\]
giving \(\operatorname{errorPaid}\) without division by an activity.

The injective subtype inclusions into the full molecule alphabet and
\(q\le Q.\exp\) give \(\operatorname{goods}\) and
\(\operatorname{gross}\):
\[
\begin{aligned}
&\operatorname{Ac.Hit}\,
 H.\operatorname{smallAt}\,(\operatorname{radiusB}\alpha)\,
 \bigl(i\mapsto H.\operatorname{ours}m\,k\,r\,t\,i.\mathrm{val}\bigr)\,
 q\,\bigl(H.\operatorname{faresP.ceiling}m\,k\,r\,t\bigr),\\
&\operatorname{Ac.Hit}\,
 H.\operatorname{largeAt}\,(\operatorname{radiusB}\alpha)\,
 \bigl(i\mapsto H.\operatorname{ours}m\,k\,r\,t\,i.\mathrm{val}\bigr)\,
 q\,\bigl(H.\operatorname{faresP.ceiling}m\,k\,r\,t\bigr).
\end{aligned}
\]
Only the support-exponent factor is weakened, using its nonnegative
cover number and the original nonnegative weights.

### 7.3 Why one eventual tail certifies every period

The source's tree degree price is exactly
\[
\operatorname{degreePrice}B\,\gamma\,\delta
=4(2B+1)^4\gamma/\delta.
\]
Fix \(L\), \(\mu>0\), \(k\in\mathbb N\), and \(a,b>0\) before
taking \(x\) sufficiently large. The original notation has the exact meaning
\[
\operatorname{Rate}G L a w
\quad\Longleftrightarrow\quad
\forall v>a,\ \forall^{\mathrm{eventually}}x,\quad
|w(x)|\le(\operatorname{betaF}G x L)^v.
\]
There is no separate sign condition on \(w\). The proof uses
\[
\operatorname{Rate}G L\,Q.\mathrm{rate}
   \bigl(x\mapsto Q.\operatorname{overture}L\mu x k\bigr),
\]
\[
\operatorname{Rate}G L\,Q.\mathrm{rate}
   \bigl(x\mapsto Q.\operatorname{mergeScale}L\mu x k\bigr),
\]
and
\[
\operatorname{Rate}G L\,0
 \bigl(x\mapsto(2\operatorname{radiusB}x+1)^4\bigr).
\]
The root-price rate follows by adding the actual monitor-cutoff bound
with coefficient \(\mu/16\) to the power
\((\operatorname{betaF}G x L)^{Q.\mathrm{rate}}\).
The negative exponent \(Q.\mathrm{rate}<0\) supplies the eventual
constant bound \(1/2\), including after multiplication by the
radius-fourth-power price.

The exact conclusion of \(\operatorname{Target.certify}\) is
\[
\begin{gathered}
0<Q.\operatorname{overture}L\mu x k
 \le Q.\operatorname{mergeScale}L\mu x k\le\frac12,\\
\operatorname{degreePrice}(\operatorname{radiusB}x)
       (Q.\operatorname{overture}L\mu x k)\,a\le\frac12,\\
\operatorname{degreePrice}(\operatorname{radiusB}x)
       (Q.\operatorname{mergeScale}L\mu x k)\,b\le\frac12.
\end{gathered}
\]
The first inequality uses positivity of \(\operatorname{betaF}\) on
the same eventual tail and the exact factor \(20\).
The radius bound comes from \(\operatorname{Census.width\_rate}\);
no finite volume is chosen in this scalar step.

Now fix \(j\in\mathbb N\), \(a\ge0\), \(\delta>0\),
\(\delta'>0\), and
\[
a+\delta'+\delta\le Q.\exp.
\]
The source's \(\operatorname{Renewed}j\,a\,\delta\,\delta'\,H\)
contains all seven fields:
\[
\begin{aligned}
&0\le a,\\
&\operatorname{Ready}\,H.\operatorname{smallAt}\,
 (\operatorname{radiusB}\alpha)\,(H.\operatorname{thinPay}j)\,
 (a+\delta')\,
 (Q.\operatorname{overture}L\mu\alpha j)\,
 \delta\,\frac12,\\
&\operatorname{Ac.Hit}\,H.\operatorname{largeAt}\,
 (\operatorname{radiusB}\alpha)\,(H.\operatorname{broadPay}j)\,
 (a+\delta')\,
 (Q.\operatorname{quantum}L\mu\alpha\,0\,j\,1\,0),\\
&\operatorname{degreePrice}(\operatorname{radiusB}\alpha)
 (Q.\operatorname{mergeScale}L\mu\alpha j)\,\delta'\le\frac12,\\
&Q.\operatorname{mergeScale}L\mu\alpha j\le\frac12,\qquad
0<\delta',\qquad
a+\delta'+\delta\le Q.\exp.
\end{aligned}
\]
The \(\operatorname{Ready}\) hit bound is at the full exponent
\((a+\delta')+\delta\). Its budget is furnished by
\(\operatorname{goods}\); positivity, the degree bound and
\(1/2<1\) fill its remaining fields. The marked
\(\operatorname{gross}\) bound uses
\(a+\delta'\le a+\delta'+\delta\le Q.\exp\).

Thus \(\operatorname{Cash.anew}\) has the literal quantifier order
\[
\begin{aligned}
&\text{fix }Q,L,\mu>0,W,o,C,j,a,\delta,\delta'
 \text{ satisfying the above conditions};\\
&\forall^{\mathrm{eventually}}x,\quad
\forall c,f,S,T,R,\quad
\forall H:\operatorname{Cash}W x\mu L Q o C T R,\\
&\hspace{45mm}\operatorname{Renewed}j\,a\,\delta\,\delta'\,H.
\end{aligned}
\]
The tail is independent of these later periods, tubes, representatives
and Cash witnesses. It is not asserted to be common to all derivative
orders \(j\) or arbitrary earlier choices of \(L,\mu,\delta,\delta'\).

Finally, \(\operatorname{quotesTogether}\) intersects the already supplied
\(\operatorname{Target.issue}\) tail with this exact renewal tail and
the chosen negative-power price. Its existing
\(\operatorname{Expense}\) requires
\[
Q.\mathrm{rate}<X.\mathrm{wanting}<0,\qquad
X.\mathrm{earn}+X.\mathrm{two}+X.\mathrm{one}\le Q.\exp,
\]
and gives, on the same tail,
\[
Q.\operatorname{mergeScale}L\mu x X.\mathrm{degrees}
\le(\operatorname{betaF}G x L)^{X.\mathrm{wanting}}.
\]
The order is: choose the block floor; then \(L\); then eventual \(W\);
then \(\mu,C,o\); then eventual \(x\); then all actual periods and
\(\operatorname{Works}\) data. With \(\operatorname{Stamp}T\) and the
actual \(\operatorname{Intake}\), it applies
\(\operatorname{Cash.circulates}\) to obtain a Cash witness and the
above \(\operatorname{Renewed}\) for that same witness.

Sources: analytic
`OptionCost.lean::{Target,goal,costs}`,
`SalesRoot.lean::{faresP,supportP,unionP,ticketsP,shapeW,reward,ours,
attends,charged,price_nn,positive_volume,rate_root,rate_none}`,
`Expenses.lean::{unitQ,anyF,pick,forced_cost}`,
`Colony.lean::{ThinP,ThickP,entries,deposits}`,
`Threshold.lean::{gross,goods,thinPay,broadPay,coinPay,errorPaid,
quantum,mark,quantum_form,overture,mergeScale,tempo,overture_pos,certify}`,
`Fire.lean::{Renewed,anew}`,
`IssuePlan.lean::{Expense,Ledgered,quotesTogether}`;
`Push/ABSOLUTE_SUMS/Buy.lean::quote`,
`Delay.lean::{fineMonitor,hatWin}`,
`Reserves.lean::{polyPrice,extract,treeYield}`,
`Weigh.lean::{stretch,degreePrice}`, and `Forest.lean::Ready`.

## 8. The actual unmasked Captain extension and its covariance germ

This section keeps the analytic inputs supplied by
\(\operatorname{Flux.launch}\), \(\operatorname{Flux.coterie}\) and
\(\operatorname{Glass.portal}\) explicit. It reconstructs the measure,
covariance, locality and germ argument that consumes them.

### 8.1 The complete native extension before the mask

For \(I:\operatorname{Finset}(\operatorname{Tubular}fG)\), the source
defines the actual real-valued function
\[
\begin{aligned}
&\operatorname{bars}I\,X\,p\,R\,\text{Ñ}\,W\,a\,l\\
&=\int_{F.\mathrm{Slice}G}
   \left[
   \int_{\operatorname{Poll.Body}(\mathord{\uparrow}I)}
   \operatorname{lens}_0
      (\operatorname{Pond.circuit}I(X.\mathrm{relating}),z)\,
   \operatorname{Polar.floating}
      (X.\operatorname{wrapY}Y)\,a\,R\,W\,\text{Ñ}\,
      (\operatorname{Pond.spill}I\,z)\,
      (\operatorname{own}p)\,l\,p\,
       d\operatorname{volume}(z)
   \right]d(F.\operatorname{order}G)(Y).
\end{aligned}
\]
Here \(\operatorname{Poll.Body}(\mathord{\uparrow}I)\) is the source body on the subtype
of members of \(I\), exactly as in \(\operatorname{Pond.circuit}\).
The integrand is the complete unmasked finite product
\(\operatorname{Polar.floating}\); its own finite coverage set is
\(\operatorname{own}p\). Both the local Gaussian determinant and the
quadratic density are present.

The unmasked source field in this formula is the original
\(\operatorname{Vine.worldZ}\). Its complete affine offset is defined by
\[
\begin{aligned}
\operatorname{Vine.leanB}X
 &=X.\mathrm{form}^{\mathsf T}
       \operatorname{stand}(\operatorname{Vine.bar}X\,0),\\
\operatorname{Vine.well}X
 &=-X.\mathrm{kernelA}^{\mathsf T}\operatorname{Vine.leanB}X,\\
\operatorname{Vine.voltage}X
 &=\operatorname{erect}G(\operatorname{Vine.well}X),\\
\operatorname{Vine.worldZ}X\,\beta\,z
 &=\operatorname{Vine.voltage}X
       +(\sqrt\beta)^{-1}X.\operatorname{atmos}z.
\end{aligned}
\]
The complete selected row \(\operatorname{Vine.bar}\) uses the original
\(\operatorname{scale}\) and \(\operatorname{Vine.strain}\); the latter
retains \(\operatorname{Scroll.freely}\), the full oriented row and
\(X.\operatorname{signal}\). With the actual Room and manifest premises,
\(\operatorname{strains}\) proves equality with the physical
\(\operatorname{realPath}\) on every selected row. Consequently,
\[
X.\operatorname{linearBill}=\operatorname{Vine.leanB}X,\qquad
X.\mu=\operatorname{Vine.voltage}X,\qquad
X.\operatorname{liftA}\beta z=\operatorname{Vine.worldZ}X\beta z.
\]
At neighboring configurations with the roster held fixed, manifest need
not hold. The unmasked continuation keeps \(\operatorname{worldZ}\);
the physical mean identity is used with its stated hypotheses.

The source then defines, for the original coarse support \(H\) and radius
\(B\),
\[
\begin{aligned}
&\operatorname{seating}H\,B\,X\,W\,a\,l\,p\,R\,\text{Ñ}\\
&\quad=
\operatorname{likely}_{i:S.\mathrm{Choices}}
\left[
 \operatorname{bars}(\operatorname{podium}S G H B)
   ((\operatorname{preps}X(\operatorname{roster}p)).\operatorname{taggedL}i)
   \,p\,R\,\text{Ñ}\,W\,a\,l
\right],
\end{aligned}
\]
and
\[
\begin{aligned}
&\operatorname{shelter}X\,W\,a\,p\,R\,\text{Ñ}\,l\\
&=
\begin{cases}
\operatorname{seating}(\operatorname{ground}R T l X.B p)
 X.B\,X\,W\,a\,l\,p\,R\,\text{Ñ},
 &\operatorname{Ac.Spark}(\operatorname{areas}R T l X.B)p
  \ \land\ \operatorname{troupe}T R l X.B p,\\
0,&\text{otherwise}.
\end{cases}
\end{aligned}
\]
The existing \(\operatorname{preps}\) fixes the actual roster, not a
new seed alphabet.

In \(\operatorname{Shield.selfish}\), use its original local binders
\(U:\operatorname{Cash}W\,s\,\mu\,L\,Q\,o\,C\,T\,R\) and
\(H:\operatorname{Support}c\), with
\(U.\mathrm{unionP}p\subseteq H\). For a manifest coat with
\(X.x=s\), \(X.\mathrm{width}=o.K\), and healthy whole support
\(U.\mathrm{unionP}p\), its exact argument is
\[
\begin{aligned}
&\int
 \operatorname{Polar.floating}
  (X.\operatorname{wrapY}Y)o.a R W Q.\mathrm{table}\,
          w\,(\operatorname{own}p)Q.\mathrm{halo}p\,
 dX.\mathrm{dice}(w)\\
&=\int
 \operatorname{Polar.floating}
  (X.\operatorname{wrapY}Y)o.a R W Q.\mathrm{table}\,
          (\operatorname{spill}I z)(\operatorname{own}p)Q.\mathrm{halo}p\,
 d(\operatorname{arch}I(X.\mathrm{relating}))(z)\\
&=\int
 \operatorname{lens}_0(\operatorname{circuit}I(X.\mathrm{relating}),z)\,
 \operatorname{Polar.floating}
  (X.\operatorname{wrapY}Y)o.a R W Q.\mathrm{table}\,
          (\operatorname{spill}I z)(\operatorname{own}p)Q.\mathrm{halo}p\,
 d\operatorname{volume}(z).
\end{aligned}
\]
Here \(I=\operatorname{podium}S G H X.B\) is the source's fixed
native index set. The full covariance is positive definite, and its entire
principal covariance is positive definite by injectivity of the subtype
inclusion. The first equality uses confinement from
\(\operatorname{Borough.flops}\). On the healthy support,
\(\operatorname{Polar.afterborn}\) identifies the complete floating
product with the actual body. Integrating the displayed equality over
the full Haar slice gives \(\operatorname{bars}=\operatorname{attains}\).

Returning to the original Cash binder \(H\), for arbitrary coarse
configurations, \(\operatorname{finbars}\) and
\(\operatorname{shelterB}\) prove Borel measurability of these explicit
integral formulas. This does not assert that every off-health principal
matrix is positive definite or that its algebraically defined
\(\operatorname{lens}_0\) is a normalized probability density there.
The probability-density identification is used where its positivity
premise is supplied.

The same principal-covariance equality and complete floating locality give
\(\operatorname{synchron}\), hence \(\operatorname{shelters}\):
\(\operatorname{shelter}\) is \(\operatorname{LocalOn}\) its entire
native ground. For an unforced molecule,
\[
(\operatorname{roster}p).\operatorname{flags}=\varnothing,
\]
\(\operatorname{agreement}\) gives, for every actual coarse configuration,
\[
\begin{aligned}
H.\operatorname{emerging}X p
={}&\operatorname{masked}
  (\operatorname{Pressure.temp}X.x)(H.\operatorname{unionP}p)\\
&\quad
 \left(V\mapsto
   \operatorname{shelter}(\operatorname{vary}X V)
          W o.a p R Q.\mathrm{table}Q.\mathrm{halo}\right)(X.V).
\end{aligned}
\]
The proof splits healthy and unhealthy configurations. On the healthy
branch, the actual planted and prepared coats have the same whole stencil.
On the unhealthy branch, the exact native inventory test forces the
entry to vanish. No derivative of the discontinuous mask is taken.

### 8.2 Why the gliding inverse is continuous on a neighborhood

The source's exact condition is
\[
\operatorname{Hue}X
\quad\Longleftrightarrow\quad
\operatorname{ContinuousOn}
 \left(t\mapsto
  X.\mathrm{shutter.pad}(\operatorname{glide}(X.\mathrm{plate},t))\right)
 [0,1].
\]

Fix a finite period, a coat \(X\), a normed real parameter space \(E\),
a point \(x:E\), and a full configuration probe
\(V:E\to\operatorname{Config}Gc\). The inputs to
\(\operatorname{eventual\_hue}\) are the actual
\[
\operatorname{Glass}P X V x j W
\quad\text{and}\quad
\operatorname{Rotator}P L\eta r Q Y X.
\]
The \(\operatorname{Glass}\) field \(\operatorname{lifts}\) says
\(V(x)=X.V\). Its \(\operatorname{vest}\) gives continuity of the
complete plate at \(x\). With the source's
\[
A(y)=(\operatorname{vary}X(V(y))).\mathrm{plate},
\qquad
D=X.\mathrm{shutter},
\]
one has \(A(x)=X.\mathrm{plate}\).

At \(y=x\), the actual \(\operatorname{Allow.glide}\) receipt and its
full native principal-window bound give
\[
\forall k\ \forall t\in[0,1],\qquad
\det\bigl(D.\operatorname{principal}
                  (\operatorname{glide}(A(x),t))k\bigr)\ne0.
\]
For each native window \(k\), the determinant is continuous jointly at
every \((x,t)\). The open nonzero-determinant set contains
\(\{x\}\times[0,1]\). Compactness of the complete interval supplies one
neighborhood of \(x\) on which this fixed window remains nonsingular for
every \(t\in[0,1]\). Intersect these neighborhoods over the finite set of
native windows.

On that common neighborhood, each complete principal inverse varies
continuously in \(t\). Its padded column is that inverse inside the
original window and zero outside. Therefore
\[
\forall^{\mathrm{eventually}}y\in\mathcal N(x),\qquad
\operatorname{Hue}(\operatorname{vary}X(V(y))).
\]
The source does not give a numerical neighborhood radius, nor one uniform
over periods, coats or all probes. This finite-period germ is sufficient
for the derivative comparison below.

For any whole coarse gauge \(z:\operatorname{Site}c\to G.\mathrm{El}\),
the complete matrix identity from Section 2 gives
\[
\begin{aligned}
&(\operatorname{sluice}X z).\mathrm{shutter.pad}
       (\operatorname{glide}((\operatorname{sluice}X z).\mathrm{plate},t))\\
&\qquad=
\operatorname{Hues.sheen}X z\,
 X.\mathrm{shutter.pad}(\operatorname{glide}(X.\mathrm{plate},t))\,
 (\operatorname{Hues.sheen}X z)^{\mathsf T}.
\end{aligned}
\]
Thus \(\operatorname{Hue}\) is transported by the same invertible
whole-color gauge action. \(\operatorname{royals}\) then interchanges
only continuous finite-dimensional trace integrands with the interval
integral. The complete
\(\operatorname{ArmA}\), \(\operatorname{ArmS}\), and
\(\operatorname{condensation}\) are invariant. The blank plate is unchanged,
and both actual determinant terms are kept.

### 8.3 Full local-density conjugation

The algebraic input \(\operatorname{vibrance}\) is exact. For native
real square matrices satisfying
\[
AH=HZ,\qquad HH^{\mathsf T}=1,
\]
it supplies an invertible linear isometry \(E\) on the whole finite
body, with
\[
(E t).\mathrm{ofLp}=H\,t.\mathrm{ofLp},\qquad
\det A=\det Z,\qquad
A^{-1}H=HZ^{-1},
\]
and hence
\[
\operatorname{lens}_0(A,E t)=\operatorname{lens}_0(Z,t).
\]
The determinant equality follows from
\(\det(A)\det(H)=\det(H)\det(Z)\) and
\(\det(H)\ne0\). Orthogonality gives
\[
\begin{aligned}
\operatorname{dotProduct}(Ht,A^{-1}Ht)
&=\operatorname{dotProduct}(Ht,HZ^{-1}t)\\
&=\operatorname{dotProduct}(t,Z^{-1}t).
\end{aligned}
\]
No determinant or volume factor remains: \(E\) preserves the native
Euclidean volume. This algebraic identity itself does not require
positive definiteness.

In \(\operatorname{coastal}\), fix
\(i:\operatorname{Finset}(\operatorname{Bond}f)\), and retain every
color at its bonds:
\[
\operatorname{lensS}iG=i\times G.\operatorname{ColorIndex}.
\]
The exact source local bindings are
\[
\begin{aligned}
B&=\operatorname{lensS}iG,\qquad
Y=\operatorname{rinse}Xz,\qquad
E=\operatorname{Hues.sheen}Xz,\\
H&=\operatorname{circuit}B E,\qquad
A=\operatorname{circuit}B(X.\mathrm{relating}),\qquad
Z=\operatorname{circuit}B(Y.\mathrm{relating}).
\end{aligned}
\]
Color completeness of \(B\) makes its off-block matrix couplings under
\(E\) vanish. Consequently the whole principal matrices satisfy
\[
ZH=HA,\qquad HH^{\mathsf T}=1.
\]
The source instantiates \(\operatorname{vibrance}\) with these matrices,
giving its finite-body isometry \(V\):
\[
\operatorname{lens}_0(Z,Vt)=\operatorname{lens}_0(A,t),
\qquad
\operatorname{spill}B(Vt)
 =\operatorname{weep}Xz(\operatorname{spill}B t).
\]

The \(\operatorname{coastal}\) hypotheses remain
\[
\operatorname{Intake}P T X.x R,\quad
\operatorname{ShellAccess}S G X.x W X.\mathrm{width}d,\quad
\operatorname{LocalRatio}\text{Ñ},\quad
0<aX.t,\quad4aX.t<\text{Ñ}.\mathrm{radius},\quad
\operatorname{Hue}X.
\]
First use the measure-preserving whole Haar map \(\operatorname{pairs}Xz\);
then use the native isometry \(V\) in the full finite-body volume.
The density equality above supplies exactly the transformed Gaussian
factor.

\(\operatorname{Stained.fights}\) compares every unmasked
\(\operatorname{ember}\) factor at the same transformed complete fields:

- The packet branch retains its connectivity and seed tests, full
  \(\operatorname{plumeLog}\), original chart and condensation sums,
  all compulsory storms, \(\operatorname{Contract.order}\),
  ticket/profile factors and enforcement mask.
- The inherited forced branch uses its actual whole-field gauge
  invariance and the same enforcement factor.
- The logarithmic branch compares all six frost cases, all three short
  cases, and all five spins cases before applying \(\exp(\cdot)-1\).
  The spins proof uses complete ordered products and both endpoint
  fields, with the exact \(-1/2,+1/2,+1/2\) coefficients.
- The \(\operatorname{WarningAt}\) branch retains the native full
  detection identity.

The source's \(\operatorname{flight}\) gives
\[
\operatorname{worldZ}(\operatorname{sluice}Xz)\,R.\beta
                         (\operatorname{weep}Xz w)
=
\operatorname{spinRow}Sz(\operatorname{worldZ}X\,R.\beta\,w),
\]
so those pointwise identities use the full native unmasked affine field.
Its equality with the physical \(\operatorname{liftA}\) at a manifest
Room coat has the premises stated in Section 8.1.
Multiplying all factors, then integrating under the two unchanged
probability/volume measures, proves
\[
\operatorname{bars}(\operatorname{lensS}iG)
     (\operatorname{rinse}Xz)\,p\,R\,\text{Ñ}\,W\,a\,l
=
\operatorname{bars}(\operatorname{lensS}iG)
      X\,p\,R\,\text{Ñ}\,W\,a\,l.
\]
No analytic derivative estimate is inferred from this identity alone.

### 8.4 The everywhere-defined gauge average and its healthy germ

The original extension is
\[
\begin{aligned}
&\operatorname{fringe}X\,W\,a\,p\,R\,\text{Ñ}\,l\\
&\quad=
\int_{z:\operatorname{Site}c\to G.\mathrm{El}}
 \operatorname{shelter}(\operatorname{rinse}Xz)
            W a p R\text{Ñ}l\,
 d\left(\operatorname{Measure.pi}
           (\lambda\,i:\operatorname{Site}c,\ G.\operatorname{probHaar})\right)(z).
\end{aligned}
\]
This is a full compact-gauge probability average. For every fixed whole
gauge \(z\), right multiplication by \(z\) on that same product measure is
measure preserving. The identity
\[
\operatorname{gauge}u(\operatorname{gauge}zV)
=\operatorname{gauge}(u z)V
\]
therefore gives \(\operatorname{frieze}\), the exact gauge invariance
of \(V\mapsto\operatorname{fringe}(\operatorname{vary}XV)\).
The source also proves Borel measurability and
\(\operatorname{LocalOn}(H.\operatorname{unionP}p)\) by integrating
the previously established whole-ground \(\operatorname{shelters}\)
identity. These properties hold for the actual extension on all \(V\).

Now assume the original
\[
\operatorname{Oboe}H\,j\,v\,B\,k\,A\,b\,\Xi,
\qquad
X.x=s,\quad X.\mathrm{width}=o.K,\quad X.\chi=\chi,
\]
\[
(\operatorname{roster}p).\mathrm{flags}=\varnothing,\qquad
\operatorname{Healthy}(\operatorname{Pressure.temp}s)
                       (H.\operatorname{unionP}p)X.V.
\]
For every finite-dimensional real \(E\), probe
\(V:E\to\operatorname{Config}Gc\), and \(x:E\), assume
\(V(x)=X.V\) and the source's \(\operatorname{Mode}Vxjv\).
Here \(\operatorname{Mode}\) means \(v\ge0\) and a full native matrix
\(\operatorname{Brush}j(\operatorname{royalty}G)v\) bound at every
link. The source's
\(\operatorname{Brush}j\,u\,d\,f\,x\) means
\[
f\text{ is }C^j\text{ at }x,\qquad d\ge0,\qquad
\forall n\le j,\quad
\|\operatorname{iteratedFDeriv}_{\mathbb R}^{\,n}f(x)\|
\le u\,d^n.
\]
These are complete multilinear operator norms.

The \(\operatorname{Oboe.flow}\) field supplies \(\operatorname{Glass}\)
for each actual planted-and-tagged coat. Section 8.2 gives its
\(\operatorname{Hue}\) on a neighborhood. There are finitely many
\(S.\operatorname{Choices}\), so one finite intersection works for all
these actual tags.

\(\operatorname{spices}\) compares the planted-and-varied and
prepared-and-varied coats on the whole required ground. Its premise is
health at the fixed anchor configuration, together with the empty roster
flag set; neighboring probes are not required to satisfy that health
test. The covariance identity of Section 8.3 then applies to every whole
gauge at each point of this neighborhood. The original scale conditions
are supplied by the same Cash laws:
\[
0<o.a\,\operatorname{Pressure.fiery}G s L,\qquad
4o.a\,\operatorname{Pressure.fiery}G s L<Q.\mathrm{table.radius}.
\]
Integrating a constant under the full gauge probability gives
\(\operatorname{rainbow}\):
\[
\begin{aligned}
\forall^{\mathrm{eventually}}y\in\mathcal N(x),\quad
&\operatorname{fringe}(\operatorname{vary}X(Vy))
                  W o.a p R Q.\mathrm{table}Q.\mathrm{halo}\\
&=\operatorname{shelter}(\operatorname{vary}X(Vy))
                  W o.a p R Q.\mathrm{table}Q.\mathrm{halo}.
\end{aligned}
\]
This is a germ equality along the original whole-field probe.

The actual imported \(\operatorname{Flux.coterie}\) receipt supplies the
\(\operatorname{Brush}\) bound for each complete \(\operatorname{bars}\).
\(\operatorname{Oboe.carapace}\) retains all tags. If
\(v=\#S.\operatorname{Choices}>0\) is the local source binding in that
proof, its scalar average is paid by the exact equality
\[
v^{-1}\bigl(v\,B\,\Xi.\operatorname{meant}p k\bigr)
=B\,\Xi.\operatorname{meant}p k.
\]
\(\operatorname{Oboe.castles}\) then handles both the actual
Spark/troupe branch and the zero branch of \(\operatorname{shelter}\).
\(\operatorname{Brush.shimmy}\) transports the bound through the
neighborhood equality above. No derivative is taken through a chosen
gauge, changing tag, support selector, or mask.

### 8.5 The complete analytic price retained by the certificate

The source's \(\Xi:\operatorname{Utopia}H j v d r C'\chi\) contains
the full \(\operatorname{Buy}\), \(\operatorname{Sales}\), \(\operatorname{Stamp}T\),
pointwise \(\operatorname{Brush}\) inputs, and the joint warning estimate.
Its last field has the exact form
\[
\begin{aligned}
&\forall F\ \forall X:\operatorname{Coat}T F,\quad
X.x=s\ \Longrightarrow X.\mathrm{width}=o.K
\ \Longrightarrow X.\chi=\chi
\ \Longrightarrow X.\mathrm{manifest}\\
&\qquad\Longrightarrow
\forall v:\operatorname{Finset}(\operatorname{WarningAt}c f),\quad
X.\mathrm{dice.real}
 \bigl(X.\operatorname{catastrophe}(o.\xi/2)R.\beta v\bigr)
\le(\Xi.\mathrm{rad}^{\,2})^{\#v}.
\end{aligned}
\]
Here \(v\) in the final quantifier is the source warning set, not the
earlier real probe-rate parameter. It is an arbitrary finite set and
all warnings read the same actual Gaussian field.

The direct \(\operatorname{Utopia.whittle}\) assembly retains its
original intermediate choices. It chooses
\[
-\frac12<t<Q.\mathrm{rate}<0,\qquad
g(x)=(\operatorname{betaF}G x L)^t,
\]
and sets \(\Xi.\mathrm{rad}=g(x)\). The supplied optional and packet
derivative-growth prices have the source's sum
\[
Z(x)=B(x)+A(x)\ge1,
\qquad \operatorname{Rate}G\,L\,0\,Z.
\]
The returned warning amplitude is \(u=\operatorname{Coat.topStorm}D+1\).
The actual \(\operatorname{Sales}\) combination retains both optional
budgets and the complete warning-exponent fee. Each has rate \(t\);
their sum is paid on the \(Q.\mathrm{rate}\) tail because
\(t<Q.\mathrm{rate}\). The same fixed nonnegative \(C'\) is passed to
\(Q.\operatorname{pay\_for}\) for the actual \(\beta=R.\beta\).

For the joint probability, \(\operatorname{Coat.alarm\_bills}\) is
requested at exponent \(2t-1\). Its real output \(Y(x)\) obeys,
on the same scale tail,
\[
0\le Y(x)\le(\operatorname{betaF}G x L)^{2t}
           =g(x)^2.
\]
The strict exponent gap is exactly
\[
2t-(2t-1)=1.
\]
For every actual finite warning set \(v\), its existing complete-field
bound therefore gives
\[
\begin{aligned}
X.\mathrm{dice.real}
 \bigl(X.\operatorname{catastrophe}(o.\xi/2)R.\beta v\bigr)
&\le Y(x)^{\#v}\\
&\le(g(x)^2)^{\#v}.
\end{aligned}
\]
The last equality uses the positive actual
\(\operatorname{betaF}\) from the same Intake/Works data. All warnings
retain the one common covariance; the proof raises one joint bound,
rather than multiplying individual warning probabilities.

For completeness, the \(\operatorname{Utopia.stream}\) input ranges
over every finite-dimensional real \(E\), actual \(F,X\),
\(A:E\to\operatorname{Config}Gc\),
\(b:E\to\operatorname{Directions}Gf\),
\(z:E\to\operatorname{Air}fG\), \(y:E\), and
\(Z:\operatorname{Air}fG\). It requires the same scale, width, \(\chi\),
manifest, \(\operatorname{Mode}A y j v\), and
\(\operatorname{Clutch}X Z o.a R.\beta d y j A b z\).
For every finite coverage set \(k\), every native \(i:\operatorname{Head}S\),
and health on \(H.\operatorname{supportP}i\), its actual conclusion is
\[
\begin{aligned}
&\operatorname{Brush}j\\
&\quad
 \bigl(\operatorname{stout}S Q.\mathrm{halo}X.B
       (Q.\operatorname{costs}L\mu R.\beta s C')
       \Xi.\mathrm{goalsK}\,\Xi.\mathrm{goalsL}\,\Xi.M\,i\bigr)\\
&\quad
 \bigl(r\,\operatorname{spanW}T R X.B Q.\mathrm{halo}i\bigr)\\
&\quad
 \left(t\mapsto
  \operatorname{Polar.ember}(\operatorname{vary}X(A t))o.a R W Q.\mathrm{table}
    (b t)(X.\operatorname{input}(\operatorname{worldZ}X R.\beta Z))
    (z t)k Q.\mathrm{halo}i\right)y.
\end{aligned}
\]
The input field in the middle remains frozen at the full anchor field
\(X.\operatorname{input}(\operatorname{worldZ}X R.\beta Z)\), exactly as
required by the actual \(\operatorname{Clutch}\) comparison.

The source's \(\Xi.\operatorname{tag}\) and
\(\Xi.\operatorname{fare}\) keep the complete packet and optional
alphabet prices. Only each actual warning factor changes from
\(\Xi.M\) to \(\Xi.M\,\Xi.\operatorname{rad}\). Exact finite-product
splitting therefore gives
\[
\prod_{i\in p}\Xi.\operatorname{fare}i
=
\left(\prod_{i\in p}\Xi.\operatorname{tag}i\right)
(\Xi.\operatorname{rad})^{\#(\operatorname{blaze}p)}.
\]
The original price is
\[
\Xi.\operatorname{meant}p k=
\begin{cases}
\displaystyle
\left(\prod_{i\in p}\Xi.\operatorname{fare}i\right)
  (1+H.\operatorname{shapeW}p)^k,
 &H.\operatorname{ticketsP}0\,0\,0\,p,\\
0,&\text{otherwise}.
\end{cases}
\]
\(\operatorname{Utopia.paid}\) proves its actual
\(\operatorname{Ac.Hit}\) bound with
\(Q.\operatorname{overture}L\mu s k\).
The direct \(\operatorname{worthy}\) calculation retains
\[
\sum_{i\in p}\operatorname{spanW}T R
       (\operatorname{radiusB}s)Q.\mathrm{halo}i
\le2H.\operatorname{shapeW}p.
\]
It uses the nonempty whole footprint of each admitted vertex and all
its native lengths.

For a full \(\operatorname{Clutch}\) probe,
\(\operatorname{acreage}\) gives the complete product's
\(\operatorname{Brush}\) price with the **joint**
catastrophe indicator and derivative-growth parameter
\(r(2H.\operatorname{shapeW}p)\). Inside the joint event, it is the
full product rule using every \(\Xi.\operatorname{tag}i\).
Outside it, an actual failed warning witness and
\(\operatorname{Clutch.sleek}\) make one entire factor zero on a
neighborhood. The latter analytic supplier remains an imported input.

The analytic integration step
\(\operatorname{FlareW.tents}\) retains
\[
m=(F.\operatorname{order}G).\operatorname{prod}(X.\mathrm{dice})
\]
and an actual integrable majorant under \(m\), bounded in integral by
\(B\,\Xi.\operatorname{meant}p k\).
The imported \(\operatorname{Flux.coterie}\) transfers that majorant to
the full unmasked \(\operatorname{bars}\) along the probe. The
covariance/germ argument does not replace this dominated derivative
integral by pointwise differentiability.

### 8.6 The actual Captain output and its pre-block order

The original
\[
N:\operatorname{Captain}H\,j\,C'\,d\,v\,Y\,A\,b\,r\,B\,q\,k\,\chi
\]
contains \(\operatorname{Utopia}\), \(\operatorname{Oboe}\), and all
additional scalar conditions
\[
q\ge0,\quad Y\ge0,\quad
\operatorname{Pressure.temp}s\le Y,\quad v>0,\quad B\ge0,
\]
\[
\operatorname{Sailor}G\,Y\,q\,j,\qquad jq\le v.
\]
The source's \(\operatorname{Sailor}\) controls actual whole-field
increments of norm at most \(Y\), increasing a probe's
\(\operatorname{Mode}\) price by \(q\).

For \(p:\operatorname{Molecule}S\) with empty roster flags, and
\(X.x=s\), \(X.\mathrm{width}=o.K\), \(X.\chi=\chi\), use the source's
local binding
\[
L(V)=\operatorname{fringe}(\operatorname{vary}XV)
        W o.a p R Q.\mathrm{table}Q.\mathrm{halo}.
\]
\(\operatorname{Captain.sextant}\) proves, for every full
\(V:\operatorname{Config}Gc\),
\[
H.\operatorname{emerging}(\operatorname{vary}XV)p
=
\operatorname{masked}(\operatorname{Pressure.temp}s)
                 (H.\operatorname{unionP}p)L(V),
\]
and
\[
\operatorname{Healthy}(\operatorname{Pressure.temp}s)
 (H.\operatorname{unionP}p)V
\Longrightarrow
\operatorname{Ore}V L v
 \bigl(B\,N.\operatorname{conduit.meant}p k\bigr)j.
\]
The original \(\operatorname{Ore}\) quantifies every finite-dimensional
real parameter space \(E\), every whole-configuration probe \(U\), and
every anchor \(x\):
\[
U(x)=V,\quad \operatorname{Mode}U x j v
\Longrightarrow
\operatorname{Brush}j
 \bigl(B\,N.\operatorname{conduit.meant}p k\bigr)1(L\circ U)x.
\]
The result applies at the arbitrary healthy \(V\) by rebasing the same
coat to \(\operatorname{vary}XV\). It does not assume the original
anchor was the only healthy configuration.

For the existence statement, \(\operatorname{Oboe.ell}\) imports
\(\operatorname{Flux.launch}\) and intersects its scale tail with
\(\operatorname{Glass.portal}\). The direct
\(\operatorname{March.entrance}\) assembly then chooses the source's
\(\operatorname{Canary}\) constants through \(\operatorname{Eider.weave}\)
and a whole-increment constant \(Z>0\) through
\(\operatorname{March.oar}G i\). Its literal functions are
\[
t(x)=2\operatorname{Pressure.fiery}G x L,\qquad
v(x)=(i+1)Zt(x),\qquad q(x)=Zt(x).
\]
Thus
\[
iq(x)=iZt(x)\le(i+1)Zt(x)=v(x),
\]
and the actual Room temperature bound gives
\[
\operatorname{Pressure.temp}x\le t(x).
\]
The original \(\operatorname{Rate.flame}\) supplies rate \(-1/2\)
for \(t\) and \(v\); the returned nonnegative budget is the absolute
value of the source's rate-zero \(B\).

The existence order is exactly
\[
\begin{aligned}
&\exists n=n(P,Q),\quad
\forall L:\operatorname{Side},\ n\le L.\mathrm{val},\\
&\forall D:\operatorname{Patch},\
 D.\operatorname{Branches}P.\mathrm{bind}G,\\
&\forall i:\mathbb N,\ \chi:\operatorname{Chi},\ W>0,\ \mu>0,\
 o:\operatorname{Target.Order}G W,\\
&\exists A,a,C:\mathbb R,\quad
 d,v,t,r,B,q:\mathbb R\to\mathbb R,\quad k:\mathbb N,\\
&\operatorname{Rate}G\,L\,0\,B,\qquad
\forall m,z:\mathbb N,\
 \operatorname{Rate}G L Q.\mathrm{rate}
 \left(x\mapsto
   (\operatorname{shiftG}x)^{mi}B(x)
   Q.\operatorname{overture}L\mu x(k+mi+z)\right),\\
&\forall^{\mathrm{eventually}}x,\quad
\forall c,f,S,T,\quad S.\mathrm{patch}=D,\quad
\operatorname{Stamp}T,\\
&\forall R:\operatorname{Rep}Gf,\ C':\mathbb R,\
 H:\operatorname{Cash}W\,x\,\mu\,L\,Q\,o\,C'\,T\,R,\\
&\operatorname{Nonempty}
 \bigl(\operatorname{Captain}H i C(d x)(v x)(t x)
                         A a(r x)(B x)(q x)k\chi\bigr).
\end{aligned}
\]
The source
\[
\operatorname{shiftG}x=4(2\operatorname{radiusB}x+1)
\]
has rate zero. Hence each fixed \(m,z\) has total rate
\[
0\cdot(mi)+0+Q.\mathrm{rate}=Q.\mathrm{rate}
\]
in the displayed budget. This rate statement and the Captain existence
tail preserve their own quantifier orders. They do not state one common
threshold for all \(m,z,i\).

Sources: analytic
`Levan.lean::{lens₀,magnifies,fullFuel,recommends,bars,seating,shelter,selfish}`,
`Sterad.lean::{finbars,shelterB,synchron,shelters,agreement}`,
`Stained.lean::{Hue,eventual_hue,shading,royals}`,
`Stokes.lean::{patchwork,priceHalo,respects,spinsHue,upwind,flight,perF,fights}`,
`Chintz.lean::{vibrance,coastal}`,
`Gio.lean::{spices,Oboe,carapace,castles,ell}`,
`Pattern.lean::{fringe,frieze,seam,rainbow,scenic,vows}`,
`Das.lean::{spanW,stout,Utopia,whittle}`,
`Lambent.lean::{flair,tag,fare,meant,remixes,paid,worthy,acreage}`,
`Captains.lean::{Captain,Captain.sextant,entrance}`,
`Brush.lean::{Brush,normJ,shimmy}`,
`Tint.lean::Mode`,
`Marchers.lean::{Ore,oar}`,
`Hem.lean::{Sailor,shiftG}`;
imported `March.lean::{FlareW,launch}`,
`Mercury.lean::coterie`, and `Ryme.lean::{Glass,portal}`.

## 9. What this unit closes and what remains supplied

| Direct result reconstructed here | Exact limit of the assertion |
|---|---|
| Whole gauge transport of plate, window inverse, covariance, affine mean and Haar/Gaussian body | Uses the original Funds, ShellAccess, LocalRatio and positive-covariance receipts where required. |
| Cross-forest equality on the complete required support | Assumes equality of actual parent choices there; it proves common native marginal laws, not global covariance equality. |
| Exact finite-product factorization | Requires disjoint whole supports, the separate finite-head disjointness condition, actual zero cross-covariances and locality for each Haar/tag family. |
| Exact scalar \(\operatorname{Renewed}\) producer | Fixed numerical and derivative-order inputs precede the eventual tail; all later periods and Cash witnesses share that tail. |
| Borel, whole-support local, gauge-invariant Captain extension | The extension is defined everywhere by its native integral; probability-density and derivative identifications retain their stated anchor/health hypotheses. |
| Healthy germ identification and direct Captain assembly | The nonsingularity neighborhood is finite-period and probe-dependent; the uniform derivative majorant is an additional analytic input. |

The following suppliers remain explicit:

1. The physical Cash grant, complete large-field packet bound and
   \(\operatorname{Target.issue}\). Their direct assembly has its own
   preceding derivation; this unit does not redo every pressure or annulus
   estimate.
2. The quantitative weighted-window inverse, full coercivity and
   \(\operatorname{energized}\) producers used to supply
   \(\operatorname{Rotator}\). The present gauge/locality
   calculations transport their actual finite matrices.
3. The original full-field path, predictor, gauge, chart and locality
   contracts used by the row comparisons. No replacement field map or
   truncated action is introduced.
4. The deepest measure and functional-analysis library results underlying
   native Gaussian characteristic functions, Euclidean density,
   finite-product integration and compactness. Their direct source
   applications and normalization are checked here.
5. The remaining unmasked full-field locality and mask-identification
   suppliers behind \(\operatorname{Borough.flops}\) and
   \(\operatorname{Polar.afterborn}\).
6. The analytic producers
   \(\operatorname{Clutch.pay\_busy}\),
   \(\operatorname{Clutch.chimney}\),
   \(\operatorname{Clutch.ash}\),
   \(\operatorname{Clutch.sleek}\), and their whole-probe hypotheses.
   The direct \(\operatorname{Utopia.whittle}\) and
   \(\operatorname{Utopia.acreage}\) uses retain these inputs.
7. The joint derivative-envelope and dominated-integration arguments
   behind \(\operatorname{Flux.launch}\),
   \(\operatorname{Flux.coterie}\) and
   \(\operatorname{Glass.portal}\), together with the source
   \(\operatorname{Canary}\) and complete increment bounds.
   The Captain germ argument is not a substitute for those estimates.
8. The repeated Mayer logarithm, signed forced restoration and final
   forest-averaged exponent cancellation, whose complete algebra has
   separate accepted units.

No claim of a completed transitive proof or successful official Lean replay
is made. The source registry records which direct bodies were read and
which contracts remain imported. Its passing receipt establishes source
identity and exact lexical locations only.

## 10. Pinned primary-source index

The [source registry](density_covariance_producer_source_registry.json) records
all selected source declarations and their exact pinned URLs. These direct
entrypoints identify the main calculations above.

| Calculation | Original source at the committee pin |
|---|---|
| Whole Gaussian density | [Skyline.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Skyline.lean) |
| Full plate and covariance | [Shutter.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Shutter.lean) |
| Whole gauge inverse transport | [DriftG.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/DriftG.lean) |
| Haar and physical input transport | [Shower.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Shower.lean) |
| Gaussian and mean transport | [AirG.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/AirG.lean) |
| Cross-forest inverse windows | [Lodge.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/PhysicalNext/RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP/Sward/Lodge.lean) |
| Whole cross-forest packet | [Wanton.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/PhysicalNext/RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP/Sward/Wanton.lean) |
| Every native vertex branch | [Verge.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/PhysicalNext/RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP/Sward/Verge.lean) |
| Common cross-forest reference | [Garden.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/PhysicalNext/RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP/Sward/Garden.lean) |
| Exact native Gaussian marginals | [Pond.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Pond.lean) |
| Full finite-product factorization | [Fairground.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Fairground.lean) |
| Renewal constants and scalar tail | [Threshold.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Threshold.lean) |
| All-period renewal certificate | [Fire.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Fire.lean) |
| Physical versus unmasked affine field | [Cincture.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Cincture.lean) |
| Native density extension | [Levan.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Levan.lean) |
| Finite-period nonsingularity germ | [Stained.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Stained.lean) |
| Complete density conjugation | [Chintz.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Chintz.lean) |
| Gauge-invariant extension and germ | [Pattern.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Pattern.lean) |
| Joint analytic-price assembly | [Das.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Das.lean) |
| Actual Captain and quantifier order | [Captains.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Captains.lean) |

The accompanying lexical receipt checks 93 files, 545 exact declarations,
93 original-archive matches, and 241 selected source-reference endpoints.
The reading record separates 197 definitions/contracts, 327 direct
statement-and-proof-body readings, and 21 imported contracts not fully
expanded by this unit. These counts describe recorded source inspection;
they are not a count of independently certified analytic theorems.
