# Mass coefficients, raw insertions and ordinary source order

All statements are at fixed equal even side, with one complete adjoint
Majorana, four antiperiodic cuts, the original real zero-angle Wilson weight
times its smooth convolution, and periodic $SU(2)$ link variables.
Notation and pins are in [the lane README](README.md). Write $2K=12N^4$.
Use site, donor spin, real adjoint color order, integrate the increasing
top monomial to one, and set
$$
 D=(1+\Gamma\,\mathrm{sign}(H))/2,\quad
 C=\mathrm{spinJ}^{-1}\Gamma,\quad A=CD,\quad
 Q=\lambda^T A\lambda/2,\quad L=\lambda^T C\lambda/2.
$$
The exponent is **positive**. The mass deformation is $(1-m)Q+mL$.
The notation $[m^k]$ means a polynomial coefficient, so a derivative of
order $k$ has the additional factor $k!$.

## 1. Exact inverse transforms on every fixed field word

Let $W$ be any ordered $2r$-row matrix independent of $m$ at these links,
$0\le r\le K$. Include any spectator or scalar row normalization.
Write $P=\prod_{i=1}^{2r}(W\lambda)_i$, $d=K-r$ and
$$
 F_P(m)=\int d\lambda\,P e^{(1-m)Q+mL},\quad
 S_j(P)=\int d\lambda\,P e^Q L^j/j!,\quad f_k(P)=[m^k]F_P(m).
$$
Only the top degree survives. The two quadratic elements commute. Hence
$$
 \boxed{F_P(m)=\sum_{j=0}^d m^j(1-m)^{d-j}S_j(P)},\qquad
 \boxed{\sum_{j=0}^d S_j(P)t^j=\sum_{k=0}^d t^k(1+t)^{d-k}f_k(P)}.    \tag{A}
$$
In the first formula each term comes from $Q^{d-j}/(d-j)!$.
For the second use $Q+tL=(1+t)[(1-m)Q+mL]$ at $m=t/(1+t)$,
then extend the polynomial identity to $t=-1$. The first formula
already includes $m=1$. In particular
$$
 f_k=\sum_{j\le k}(-1)^{k-j}\binom{d-j}{k-j}S_j,\qquad
 S_j=\sum_{k\le j}\binom{d-k}{j-k}f_k,\qquad f_1=S_1-dS_0.            \tag{B}
$$
For $d=0$ both first-order quantities vanish. A raw linear insertion and
a derivative agree exactly when $dS_0=0$. For a polynomial word
$P(m)=\sum_i m^i P_i$ apply (A) to each homogeneous field component of
each $P_i$, with its own $d$, then shift the power by $i$. In particular
the first derivative includes $S_0(P_1)$. Coincidences need no exception.

For $b$ odd sources written on the left of their rows and collected in
the displayed order, the source coefficient is the field coefficient times
$(-1)^{b(b-1)/2}$. Each field crosses all later sources once. Thus the
factor for $2r$ is $(-1)^r$. Equivalently the left-source coefficient is
the Pfaffian of the matrix with row blocks $(0,W)$ and $(-W^T,CD_m)$,
in source-then-field order. Direct expansion of the product with ordered
field slots $I$ gives the field coefficient
$$
 \sum_{|I|=2r}\det(W_I)\,\mathrm{sgn}(I,I^c)\,\mathrm{Pf}((CD_m)_{I^c}).
$$
The complement is in increasing order, with empty Pfaffian one. Repeated
rows give zero. Odd total field degree gives zero. This proves the signed
recursive interpretation of [Ordered.lean](Ordered.lean). No Pfaffian
has been canceled.

## 2. Kernel order and admissible divisions

Use the spectral and index inputs of [degree.md](degree.md).
At a field with $2s$ zero modes, $p(m)=F_1(m)=m^s q(m^2)$ with $q(0)>0$.
On the kernel the exponent needs $2s$ slots, and $Q$ contributes none.
Consequently $S_j(P)=f_j(P)=0$ for $j<s-r$ and the two first possible
coefficients coincide at $j=\max(0,s-r)$. If the selected rows fail to
supply independent kernel components, either coefficient can also vanish
there. For the vacuum this gives $S_s(1)=[m^s]p(m)>0$. More generally
(B) and coefficient positivity give (2) of [degree.md](degree.md).

For a fixed closed binary face field $B$, let $h$ be its Pontryagin
parity. By A09 and even chiral multiplicities, $s=h+2j$ for some
$j\ge0$. The actual integrated $Z_B(m)=\int p(m)d\mu_B$ is finite
and positive at $m>0$ if $\mu_B$ has nonzero mass. Real positivity
comes from the unit-circle spectrum, skew reality, and the orientation
at $m=1$. At $m=0$ the following distinctions are essential.

* For $h=0$ the usual massless normalization requires $z_0=Z_B(0)>0$.
  For $B=0$ the four AP free field has no zero momentum and supplies
  an open positive neighborhood at every even side. For a single period
  F/anchors (1) supplies a different neighborhood. Arbitrary even
  parity alone does not prove a positive denominator.
* For $h=1$ the vacuum is identically zero at $m=0$. The coefficient
  $z_1=[m]Z_B(m)$ is positive exactly when $\{s=1\}$ has positive
  $\mu_B$ measure. In that case $z_1=\int S_1(1)d\mu_B$. The leading
  law at either parity is $c_h\,d\mu_B/z_h$ if $z_h>0$.
  F/anchors §2 supplies eventual existence on each of the 64 classes
  with its stated smooth-index and compactness inputs. If this test
  fails, keep the polynomials undivided or verify a higher first
  coefficient independently.
* With $z_h>0$ and any integrated source polynomial $Y(m)$, at $h=1$
  the exact Laurent expansion at zero begins
  $Y(0)/(m z_1)+[m]Y/z_1+O(m)$ because $[m^2]Z_B=0$. Thus
  $Y(0)/z_1$ is a residue in mass-coefficient units, while $[m]Y/z_1$
  is the finite part. An ordinary ratio at the endpoint exists by
  removal precisely if $Y(0)=0$. At fixed links the corresponding
  condition is $m^s\mid F_P$ for local regularity of $F_P/p$.
  Polynomial divisibility by the full $p$ would be stronger.
  Integration can cancel a residue, so the two conditions are distinct.
  At $m>0$ removing $m^h$ from the vacuum changes units and cancels
  from its own probability law. It cannot be applied to every source
  polynomial at zero.
* At $h=1$ the field-order two-row constant is
  $-c_1(W P_0 C^{-1}W^T)_{12}$, with $P_0$ the orthogonal kernel
  projector. At positive mass use $-p(m)D_m^{-1}C^{-1}$ and take the
  constant by $mD_m^{-1}\to P_0$ at fixed links. The left-source sign
  is opposite. If $s>1$ this two-row term vanishes, while a higher
  saturation need not. At $s=1$ a rank-deficient restriction of the
  two rows to the kernel also gives zero.

All gauge integrations here commute with coefficient extraction by finite
linearity for integrable rows and spectators. On each fixed compact
support of the gauge law, $D$ is bounded and its minors are finite.
These facts do not bound arbitrary nonintegrable link-dependent sources.

## 3. Equation rows require the full differentiation

Use F/sources §3, with equations first. Stack $F=a^{-1/2}V_e$ and
$W=a^{1/2}V_o$. The rows are $FD_m,W$ and the correction is
$\exp(-\xi^TFD_m C^{-1}F^T\xi/2)$. Set $M=FC^{-1}W^T$.
Positive-mass square completion cancels the equation block exactly,
using $D_m^TC=CD_m$. Both sides of
$$
 \mathcal Z(m)=\exp(\xi^TM\eta)\,\mathcal Z_{\rm ord}(m)
$$
are undivided polynomials and agree identically. This supplies (A)
termwise on the ordinary surplus. In balanced degree $(k,k)$ the
left-source coefficient is $(-1)^{k(k-1)/2}\det M_{\rm sub}\,p(m)$,
and field order contributes the further factor $(-1)^k$. For odd parity
its raw constant vanishes. The linear coefficient uses $c_1$ with the
same mixed determinant. This requires varying **both** equation rows
and subtraction, at fixed gauge coupling and fixed test data. A fitted
path varying the gauge law needs its own chain rule.

In [check_source.py](check_source.py) the synthetic eight-slot $s=1$
fixture has $p(m)=(9m+16m^3)/25$. The fully differentiated $(2,2)$
coefficient equals $-36/25$. Freezing the equation and subtraction terms
at zero gives $-18/25$. The zero-mode two-field numerator has a nonzero
constant. These exact skew pencils test the signs and contact operation.
The actual lattice counterexamples and hypotheses are in [degree.md](degree.md).
