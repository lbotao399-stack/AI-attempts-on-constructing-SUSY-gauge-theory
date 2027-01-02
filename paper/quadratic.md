# What one quadratic block step integrates

[Step 6](../formal/overlay/Paper/Step06.lean) · [Step 7](../formal/overlay/Paper/Step07.lean) · [Berezin signs](sources.md) · [Gauge constraint](gauge-fluctuation.md)

Fix the gauge field. Two ways of specifying the output give different
answers even with the **same** averaging matrix $Q$. In the exact
constraint the output is $Q\lambda$. In the penalized integral the
difference between the output and $Q\lambda$ has a unit reference
Gaussian. The distinction first appears in the two-point function.

## The gauge and matter lattices

There are $2N$ gauge sites and $N$ gluino sites per axis. A matter hop
uses two fine links. For the corner averages of Step 7 let $d$ divide
$2N$ and $b$ divide $N$, both positive. Equal block ratios use $d=b$.
Equal physical cell widths use $d=2b$. If the admissibility radii of
Step 7 for these widths are $\varepsilon_d,\varepsilon_b$, choose
the [fine cutoff](cutoff.md) within
$\min(\varepsilon_d,\varepsilon_b/4)$. Then on the closed support,

$$
\|1-U_p\|\le\varepsilon_d,\qquad
\|1-(\operatorname{fermionLinks}U)_p\|\le4\cdot\varepsilon_b/4.
$$

The second inequality tiles the matter plaquette by four fine squares.
Agreement of fine links within radius $2R+1$ of the embedded matter
site implies agreement of the matter links to radius $R$. The extra
one counts the second link of the hop. [Both distances](../formal/overlay/Paper/Spacing.lean)
use periodic coordinate distance.

Write $A$ for the real link coordinates, $K_g$ for `gaugeForm` and
$K$ for `gluinoForm`. The former includes the tree and block penalties.
Its real dimension is $12(2N)^4$. If their determinants are the
exponentials of the site sums of $w_g,w_f$, respectively, then

$$
\begin{aligned}
\int e^{-A^T K_g A/2}\,dA
&=(2\pi)^{6(2N)^4}
  \exp\!\left(-\tfrac12\sum_{\substack{y\\\text{fine sites}}}
                        \operatorname{Re} w_g(U,y)\right),\\
\frac{\operatorname{Pf}(CK)}{\operatorname{Pf}(C)}
&=\exp\!\left(\tfrac12\sum_{\substack{x\\\text{matter sites}}}
                        \operatorname{Re} w_f(U,x)\right).
\end{aligned}
$$

Here $dA$ is product Lebesgue measure. The [first formula](../formal/overlay/Paper/GaugeIntegral.lean)
uses orthogonal diagonalization and the [real Gaussian integral](../formal/overlay/Paper/Gaussian.lean).
In the second, $C$ acts by charge conjugation on each spin block.
The identity $K^T C=CK$ makes $CK$ skew. Chirality Hermiticity makes
$\det K$ real. Along $(1-t)1+tK$, $0\le t\le1$, the real part is
strictly positive, so the determinant stays positive. The square of
the ratio is the determinant, and the ratio starts at one.
[This sign proof](../formal/overlay/Paper/Majorana.lean) also applies
to nonnormal $K$. Taking the modulus of the determinant exponential
before the square root avoids any choice of logarithm modulo $2\pi\mathrm i$.

[The two-spacings theorem](../formal/overlay/Paper/TwoSpacings.lean)
gives both factors on the same gauge fields. With the common constants
$C_0>0$, $0<r<1$ in the entry and determinant bounds, each real summand
including its half has absolute value at most $C_0/2$. Its change is
bounded by $C_0 r^R/2$ for agreement of fine links to radius $R$ for
gauge sites and $2R+1$ for matter sites.

## The exact constraint

Now take the [centered map](../formal/overlay/Paper/Center.lean) from
$3N$ to $N$ matter sites per axis. The fine gauge side here is $6N$.
The matrix $Q$ is real and $QQ^T=1$. Denote the input and output spin
matrices for charge conjugation by $C,F$ and those for chirality by
$G,H$. Thus $QC=FQ$, $QG=HQ$, $CQ^T=Q^TF$, $GQ^T=Q^TH$.
For the fine overlap $D$, use the [discarded operator and lift](fluctuation.md)

$$
B=1-Q^TQ,\quad K=BDB+Q^TQ,\quad
X=Q^T-K^{-1}BDQ^T,\quad L=QDX .
$$

The doublet plaquette bound $2^{-30}$ gives
$\operatorname{Re}K\ge2^{-30}1$. Since $KB=BK$, $KQ^T=Q^T$,
$QB=0$, the [lift equations](../formal/overlay/Paper/Compression.lean) are

$$
QX=1,\qquad BDX=0,\qquad DX=Q^TL,\qquad
1-XQ=K^{-1}BD .
$$

For a polynomial $O$ of the output column $y$, in its given order,
[the exact integral](../formal/overlay/Paper/Discard.lean) is

$$
\frac{\int d\lambda\,e^{\lambda^T CD\lambda/2}O(Q\lambda)}
     {\operatorname{Pf}(C)}
=\frac{\operatorname{Pf}(CK)}{\operatorname{Pf}(C)}
\frac{\int dy\,e^{y^T FLy/2}O(y)}{\operatorname{Pf}(F)} .
$$

Every integral takes the ordered top coefficient, with the same order
in its reference Pfaffian. To see the sign, insert a second independent
column with skew form $F$, divided by its own integral. Change both
columns by

$$
\begin{pmatrix}B&X\\Q&0\end{pmatrix}
=\begin{pmatrix}B&Q^T\\Q&0\end{pmatrix}
 \begin{pmatrix}1&X-Q^T\\0&1\end{pmatrix}.
$$

The first factor preserves $\operatorname{diag}(C,F)$ by congruence,
so its determinant is one by the nonzero reference Pfaffian. The
second factor is a shear. The measured column becomes $y$ since
$QB=0$, $QX=1$. In the exponent the mixed term vanishes by
$BCDX=BQ^TFL=0$, and $X^TCDX=FL$. The upper diagonal block is
$BCDB+Q^TFQ=CK$. This proves [the formula for every word](../formal/overlay/Paper/Constraint.lean)
even when the constant coefficient on the right vanishes.

## The Gaussian penalty

For a real rectangular average intertwining the spin matrices, take

$$
K=D+Q^TQ,\quad X=K^{-1}Q^T,\quad L=1-QX.
$$

Here $K$ is the matrix in the penalized integral. For the centered
map the same $2^{-30}$ gap applies. For the corner map use Step 7.
In either case

$$
DX=Q^TL,\qquad 1-XQ=K^{-1}D .
$$

The exponent $\lambda^TCD\lambda/2+(y-Q\lambda)^TF(y-Q\lambda)/2$
has skew matrix

$$
\begin{pmatrix}CK&-CQ^T\\-FQ&F\end{pmatrix}.
$$

The shear $\lambda=z+Xy$ leaves $O(y)$ fixed. Since $KX=Q^T$
and $X^TCK=FQ$, the resulting matrix is $\operatorname{diag}(CK,FL)$.
Consequently

$$
\frac{\int d\lambda\,dy\,e^{\lambda^TCD\lambda/2+
       (y-Q\lambda)^TF(y-Q\lambda)/2}O(y)}
     {\int d\lambda\,dy\,e^{\lambda^TC\lambda/2+y^TFy/2}}
=\frac{\operatorname{Pf}(CK)}{\operatorname{Pf}(C)}
\frac{\int dy\,e^{y^TFLy/2}O(y)}{\operatorname{Pf}(F)} .
$$

For $O=1$ the shear $y\mapsto y+Q\lambda$ instead gives
$\operatorname{Pf}(CD)/\operatorname{Pf}(C)$ on the left.
See [the elimination](../formal/overlay/Paper/Eliminate.lean),
[its reference factors](../formal/overlay/Paper/Split.lean) and the
[centered](../formal/overlay/Paper/Penalized.lean) and
[corner](../formal/overlay/Paper/BlockIndex.lean) instances.

## Which field is inserted?

Couple an external odd column $\eta$ to the output by $\eta^Ty$.
Relative to the source integral for $Q\lambda$, completing the square
in each independent field gives these multipliers.

| Output | Factor multiplying the source integral |
|---|---|
| Exact $Q\lambda$ | $1$ |
| Penalized $y$, positive reference exponent | $\exp(\eta^TF^{-1}\eta/2)$ |
| $Q\sigma$ in [`original`](sources.md#what-the-block-variable-measures) | $\exp(-\eta^TQC^{-1}Q^T\eta/2)$ |

All three use the same zero-source reference division. To recover the
last from the second multiply the entire polynomial by

$$
\exp\!\left[-\tfrac12\eta^T(1+QQ^T)F^{-1}\eta\right].
$$

Indeed $QC^{-1}=F^{-1}Q$. A source differentiation must act on the
multiplier too, including when the vacuum coefficient is zero.

### Using both auxiliaries in succession

In Step 8 the two independent columns can occur together. Take $\xi$
with form $-C$ and $\zeta$ with form $F$. For $QQ^T=1$ their source
multipliers cancel,

$$
e^{-\eta^T Q C^{-1}Q^T\eta/2}
e^{\eta^T F^{-1}\eta/2}=1.
$$

Here is a direct proof on **all** insertions, with no external source
convention. The skew matrix on $(\lambda,\xi,\zeta)$ is
$\operatorname{diag}(CD,J)$, where $J=\operatorname{diag}(-C,F)$.
To add $Q\xi+\zeta$ to the measured column, use the two off-diagonal
blocks

$$
U=Q^T\begin{pmatrix}Q&1\end{pmatrix},\qquad
V=\begin{pmatrix}Q^T\\-1\end{pmatrix}QD .
$$

Then $UV=Q^T(QQ^T-1)QD=0$, $JV=-U^TCD$. For
$W=\left(\begin{smallmatrix}0&U\\V&0\end{smallmatrix}\right)$,
$W^3=0$ and $W^T\operatorname{diag}(CD,J)=-\operatorname{diag}(CD,J)W$.
Thus $1+W+W^2/2$ preserves the form by congruence. It has determinant
one by the [three shears](../formal/overlay/Paper/NullShear.lean)

$$
\begin{pmatrix}1&U\\V&1+VU/2\end{pmatrix}
=\begin{pmatrix}1&0\\V/2&1\end{pmatrix}
 \begin{pmatrix}1&U\\0&1\end{pmatrix}
 \begin{pmatrix}1&0\\V/2&1\end{pmatrix}.
$$

The first block row maps $Q\lambda$ to $Q(\lambda+\xi)+\zeta$.
After the same unit-reference division, [the two integrals agree](../formal/overlay/Paper/Cancel.lean)
for every $O$. Only regularity is needed for the input overlap.
In particular $D$ may have a kernel. The equality compares the
**composition** with the raw source. Each auxiliary on its own still
has the contact in the table.

## Chiral identity and index

Allow an input contact matrix $R$ satisfying $R^TC=CR$, $RG=GR$.
For the overlap it is one. Suppose
$GD+DG=2DGRD$, $D^TC=CD$, $G^TC=CG$. In both calculations
$L^TF=FL$. Multiply the input chiral equation on the left by
$F^{-1}X^TC$ and on the right by $X$. The two factors needed on
the left are

$$
F^{-1}X^TCD=LQ,\qquad
F^{-1}X^TCQ^T=
\begin{cases}1&\text{exact},\\1-L&\text{penalized}.\end{cases}
$$

These follow from $DX=Q^TL$ and the respective formulas for $QX$.
Thus the output equation is $HL+LH=2LHR'L$, with

$$
R'=
\begin{cases}QRQ^T&\text{exact},\\1+QRQ^T&\text{penalized}.\end{cases}
$$

In particular the [centered map](../formal/overlay/Paper/CenteredIndex.lean)
gives $1$ or $2$ times the identity for $R=1$. The
[corner average](../formal/overlay/Paper/CellContact.lean) has
$QQ^T=b^{-4}$ on corner rows and zero on padding rows. Its penalized
contact on the active rows is $(1+b^{-4})1$.

The trace does not require an inverse for either $D$ or $L$.
In both cases $1-R'L=Q(1-RD)X$. Use $M=K^{-1}B$ in the exact case
and $M=K^{-1}$ in the penalized case. Then $XQ=1-MD$ and $M^TC=CM$.
For $Y=DG(1-RD)$,

$$
Y^TC=C(1-DR)GD=C(GD-DGRD)=-CY.
$$

Transposing the trace and cycling $C$ past its inverse yields
$\operatorname{Tr}(MY)=-\operatorname{Tr}(MY)=0$. Thus

$$
\begin{aligned}
\operatorname{Tr}H(1-R'L)
&=\operatorname{Tr}G(1-RD)XQ\\
&=\operatorname{Tr}G(1-RD)-\operatorname{Tr}(MY)
=\operatorname{Tr}G(1-RD).
\end{aligned}
$$

The [exact](../formal/overlay/Paper/ProjectedIndex.lean) and
[penalized](../formal/overlay/Paper/SchurIndex.lean) proofs work at zero modes.
If $Dz=0$ then $XQz=z$ and $LQz=0$.
If $Ly=0$ then $DXy=0$ and $QXy=y$. The two kernels therefore
correspond even when both vacuum coefficients vanish.

For the coarse rotation $V=\exp(\mathrm i\alpha H(1-R'L))$,
$V^TFLV=FL$ and $\det V=\exp(\mathrm i\alpha\nu)$, with $\nu$ the
fine axial trace. Differentiate the congruence in $\alpha$ to get
the output chiral equation. The determinant is the exponential of the
trace. [The corner calculation](../formal/overlay/Paper/CornerRotation.lean)
and the exact centered calculation give the same substitution factor
for every ordered insertion. This controls one Gaussian step at a
fixed background. The next interacting step still requires a new
gap estimate and a bound on the nonquadratic terms.
