# The original mass insertion and its orientation

Use the [original finite regulator](../mass_gap_u02_finite_measure_20261228/README.md) throughout. We work at one cutoff on the support of the nonnegative bare gauge density $g$. The order of all spin, color and site slots is the original one. Superscript $T$ is plain transpose. Write $D$ for the normalized overlap, $\Gamma$ for chirality and $C=-J_{\rm spin}\Gamma$ for charge. In particular $D^TC=CD$. Put
$$
 \widehat\Gamma=-\operatorname{sign}(H_W),\qquad
 \nu=\dim_\mathbb C\ker D|_+ - \dim_\mathbb C\ker D|_- .
$$
Here the dimensions count chiral zero modes. The exact statements about the signed integer, including evenness, are in [OverlapIndex](../mass_gap_u02_finite_measure_20261228/OverlapIndex.lean). With $P_\pm=(1\pm\Gamma)/2$ write
$$
 M=xP_++yP_-,\qquad D[x,y]=D+M(1-D),\qquad D_m=D[m,m].
$$
This page uses $M$ for a diagonal matrix. The later pages use $M$ for the positive probe mass.

## A polynomial skew form

In general $CD[x,y]$ need not be skew. Instead, choose $P$ equal to the spin diagonal $(1,0,1,0)$ on each fiber and set
$$
 X=1-PM,\qquad Y=1-(1-P)M,\qquad
 L(t)=C[1-tX(1-D)Y].
$$
[Half](WardImbalanceHalf.lean), [Split](WardImbalanceSplit.lean) and [Pair](WardImbalancePair.lean) give $P^2=P$, $P^TC=C(1-P)$, $YX=1-M$, $X^TC=CY$ and $Y^TC=CX$. Thus $L(t)^T=-L(t)$ for every complex $x,y,t$. Interchanging the two factors under $\det(1-AB)$ gives
$$
 \det L(t)=\det C\det[1-t(1-M)(1-D)] .
$$
Write $p_U[x,y]=\operatorname{Pf}_{\rm ord}L(1)$. This is an undivided polynomial even when $x$ or $y$ is zero or one. Its [square](WardImbalanceWeight.lean) is $\det C\det D[x,y]$.

At $x=y=m>0$ compare $\operatorname{Pf}_{\rm ord}L(t)$ to the original vacuum at mass $1-t(1-m)$ on $[0,1]$. Their squares agree, their initial values agree at the unit mass and the comparison vacuum never vanishes. By [continuity](WardImbalanceContinuous.lean) and [orientation along a path](WardImbalancePath.lean) their ratio stays one. Hence [the diagonal](WardImbalanceAnchor.lean) equals the original $p_m(U)$ for every positive mass, including $m>1$. The argument never divides by $p_0$.

## Complex transport

The relations
$$
 \Gamma D=-D\widehat\Gamma,\qquad
 \Gamma(1-D)=(1-D)\widehat\Gamma,\qquad
 \operatorname{tr}(\Gamma+\widehat\Gamma)=2\nu
$$
give the [matrix identity](WardImbalancePencil.lean)
$$
 D[me^z,me^{-z}]=e^{z\Gamma/2}D_m e^{z\widehat\Gamma/2}
$$
for any complex $z$. [Trace](WardImbalanceTrace.lean) takes the determinant, with factor $e^{z\nu}$. For $m>0$ both the ordered Pfaffian and $p_m e^{z\nu/2}$ are continuous along $sz$, $0\le s\le1$. The second function is nonzero and their squares agree. The diagonal fixes the sign. [Tilt](WardImbalanceTilt.lean) proves
$$
 \boxed{p_U[me^z,me^{-z}]=p_m(U)e^{z\nu(U)/2}.}                  \tag{1}
$$
There is no choice of a branch of the complex square root. In particular a turn through $2\pi i$ is consistent with the proved even index.

## Identification with the occupied mass columns

Here is a short written identification of the two independent variables. Use [Words §1](../overlap_adjoint_20261205/overlap_occupied_words_dec24.md), [Source §1](../mass_gap_d01_vanishing_sea_mass_20261229/source.md) and [Chirality §1](../mass_gap_d01_common_residual_trajectory_20261229/chirality.md). Replace the coefficients of the two sets of complete microscopic pairs by $x,y$ before expanding the *empty* reading. The occupied ket starts in exterior degree $\operatorname{rank}\Pi$ with $\Pi=(1+\operatorname{sign}H_W)/2$. The bra has degree $\operatorname{rank}P_+$. Every plus pair raises degree by two and every minus pair lowers it by two. Thus any nonzero coefficient $x^k y^\ell$ has
$$
 2(k-\ell)=\operatorname{rank}P_+-\operatorname{rank}\Pi
    =\tfrac12\operatorname{tr}(\Gamma+\widehat\Gamma)=\nu .
$$
This also fixes the **sign** of the index in (1). At equal masses the complete product has the original vacuum as its empty reading by Source (1)–(2). There are no external rows to rescale. Consequently at $x=me^z,y=me^{-z}$ the occupied expansion gives exactly (1). On the open region $0<x,y<1$ take $m=\sqrt{xy}$ and $z=\log(x/m)$. Both readings are polynomials in $x,y$, so equality there gives equality at every complex pair. This identifies the signed **empty** roster. No assertion about raw rows after a mass-dependent scaling is used.

An independent algebraic check uses the [joint centered border](../mass_gap_u04_centered_border_20261230/determinant.md). With $F$ a diagonal square root of $M$, consider
$$
 \frac{\operatorname{Pf}\begin{pmatrix} CD&F^T\\-F&-C+FCF^T\end{pmatrix}}
      {\operatorname{Pf}(-C)} .
$$
Use the same order in both auxiliary factors. When $1-M$ is invertible the block Pfaffian rule gives
$\det Y\,\operatorname{Pf}\{C[D+M(1-M)^{-1}]\}$.
Indeed the lower block is $-C(1-M)$, its inverse is $(1-M)^{-1}C$, and its Pfaffian ratio to $-C$ is one factor $1-M_i$ per complete charge pair. Congruence by $Y$ gives $L(1)$ since $Y^TC=CX$ and $XY=1-M$. The sign of the border is unchanged by flipping one auxiliary square root in both copies of the corresponding spin pair. Equivalently the identity in the root variables holds by polynomial continuation, also where $1-M$ is singular. This is a check on the empty scalar and its contact. It is unnecessary to infer a phase from the squared border identity.

## Ordinary integrals

Let $Z[x,y]=\int g(U)p_U[x,y]\,dU$, $Z_m=Z[m,m]$ and $d\pi_m=g p_m\,dU/Z_m$ with the original Haar references and gauge factors. At $g=0$ both weighted integrands in (1) are zero. For $m>0$ [Complex](WardImbalanceComplex.lean) and [Direction](WardImbalanceDirection.lean) give
$$
 F_m(z):=\frac{Z[me^z,me^{-z}]}{Z_m}
       =\mathbb E_{\pi_m}e^{z\nu/2}.
$$
The continuous representative of the index on the positive collar gives integrability, even for complex $z$. For real $z$ the density with the unequal positive masses is continuous and nonnegative by [Original](WardImbalanceOriginal.lean). For $z=i\theta$ an arbitrary rotated real projection is the original [link ratio](WardImbalanceRotate.lean).

At mass zero the determinant comparison at $z=0,1$ forces $e^\nu=1$ whenever $p_0\ne0$. Thus $\nu=0$ almost surely under the [normalized zero-mass reference](WardImbalanceZero.lean) by [Origin](WardImbalanceOrigin.lean). This argument permits zeros of both chiralities in the excluded null set. It does not identify the support of the positive law with that of the massless one.
