# A quadratic comparison for the ordered, undivided vacuum

## 1. Which measure is compared

Take the original adjoint SU(2) regulator on an even torus, with periodic gauge links and all four antiperiodic spin seams. Only the gauge factor is taken from the earlier gauge-weight note. Use the [finite definitions](../mass_gap_u02_finite_measure_20261228/README.md), including the ordered slots, charge $C$ and half-normalized overlap $D$. Write $g(U)$ for the whole [gauge density](../overlap_adjoint_20261205/gauge_weight.md) against link Haar. Matrices act on all complex slots. For a real nonnegative diagonal profile $A=\operatorname{diag}a$ put
$$
 p_a(U)=|\det[1-(1-A)(1-D(U))]|^{1/2},\qquad
 Z_a=\int g p_a,\qquad d\pi_a=g p_a\,dU/Z_a .
$$
Only the density on $g>0$ matters. We allow $a_i=0$ and include the completely massless profile. The profile for a gauge singlet is constant on each site, chirality and color triplet, with independent values for the two chiralities.

For the algebra of the skew matrix we only require equal masses on the two partners of each charge pair. Put $P=\operatorname{diag}(1,0,1,0)$ on spin, $X=1-PA$, $Y_0=1-(1-P)A$. The ordered matrix is
$$
             C[1-X(1-D)Y_0].
$$
Indeed $P^TC=C(1-P)$, $Y_0 X=1-A$, $X^TC=CY_0$, $Y_0^TC=CX$, and $D^TC=CD$. This proves skew symmetry. Its determinant equals $\det C\det[1-(1-A)(1-D)]$ by exchanging factors under the determinant. Since $|\det C|=1$, its ordered Pfaffian has modulus $p_a$. See [Pairs](WardTaperPairs.lean), [Letter](WardTaperLetter.lean) and [Pfaffian](WardTaperPfaffian.lean). In particular we do not take a Pfaffian of $C[D+A(1-D)]$ without checking skew symmetry.

For $0\le a_i<1$ the skew form also results by a diagonal congruence from $C[1-\sqrt{1-A}(1-D)\sqrt{1-A}]$. Take the diagonal on the right of the congruence to be $Y_0/\sqrt{1-A}$. On each pair the two entries multiply to one, and moving its transpose through $C$ exchanges the entries. The congruence therefore preserves the ordered Pfaffian. This gives the same auxiliary mass and contact convention as the [local mass identity, §§1–2](../overlap_adjoint_20261205/local_mass_spurion_full_sources.md). Equivalently the complete-pair source and this polynomial have identical squares and agree at the unit mass. In the integral domain of the mass variables they agree identically after fixing that common orientation. Here is the pairwise check for a nonconstant chirality profile. In the [joint centered border](../mass_gap_u04_centered_border_20261230/determinant.md) take $F=\sqrt A$ on both partners of each selected microscopic pair. Expanding the auxiliary integral on complete pairs gives the empty reading of the ordered product $\prod_\ell(1+a_\ell\sigma_\ell X_{\ell,1}X_{\ell,2})$. Each chosen pair contributes its two square roots, and the cross-pair contraction uses the same fixed order and contact as at constant mass. The [signed source](../mass_gap_u13_axial_imbalance_20261230/original.md) calculation uses only pair commutation in the block elimination. In detail,
$$
 \frac{\operatorname{Pf}\begin{pmatrix} CD&F^T\\-F&-C+FCF^T\end{pmatrix}}
      {\operatorname{Pf}(-C)}
 = \det Y_0\ \operatorname{Pf}\{C[D+A(1-A)^{-1}]\}
 = \operatorname{Pf}\{C[1-X(1-D)Y_0]\}.
$$
The lower block is $-C(1-A)$, giving one $1-a_\ell$ per complete pair. Its inverse is $(1-A)^{-1}C$. The last equality uses congruence by $Y_0$, with $Y_0^TC=CX$. This proves the identity with the sign also at singular $D$. Polynomial continuation covers $a_\ell=1$. The [positive complete-pair expansion](../mass_gap_d01_vanishing_sea_mass_20261229/source.md) and [Sites §1](../overlap_adjoint_20261205/overlap_division_sites_dec24.md) identify the nonnegative channel for the singlet masses. The energetic comparison below only uses the modulus. The absorption of a signed local source in [pressure](pressure.md) uses the actual ordered channel.

[Uniform](WardTaperUniform.lean) identifies constant chiral profiles with the two-sign ordered polynomial. [Physical](WardTaperPhysical.lean) and [Probability](WardTaperProbability.lean) identify the constant positive profile with the original normalized massive law. The [full density](WardTaperDensity.lean) is continuous using the admitted polarity extension, even though its bare factors need only agree with the physical ones on $g>0$. At the identity the massless antiperiodic vacuum is nonzero. This, full support of Haar and monotonicity below give [strict positivity](WardTaperPositive.lean) of every $Z_a$.

## 2. The one-sided estimate

Compare two arrays $U,V$ in the same physical frames. Put $O=1-D(V)$, $O'=1-D(U)$, $\Delta=O-O'=D(U)-D(V)$. Only the receiving field needs the circle identity $O^*+O=2O^*O$ in the matrix estimate. On the actual support it follows from the overlap budget, as in [Native](WardTaperNative.lean). Choose $0\le a_i<1$ and $h_i>0$ and set
$$
 R=1-A,\quad H=\operatorname{diag}h,\quad L=\sqrt{RH},\quad
 K=RL^{-1},\quad B=K^{-1},\quad Y=K\Delta K,\quad
 a'_i=a_i+(1-a_i)h_i.
$$
For physical sources take $h_i\le1$. There is no lower bound on the positive starting masses, tapers, or singular values. With $E(X)=\operatorname{Tr}X^*X$,
$$
 \boxed{p_a(U)\ \le\
 e^{[2\operatorname{ReTr}(R\Delta)+E(YH)+E(Y)]/4}\,p_{a'}(V)
 \ \le\ e^{[\sum_i h_i^2+3E(Y)]/4}\,p_{a'}(V).}                 \tag{1}
$$
Only the last inequality uses $h\le1$. Even when $p_a(U)=0$ there is no regularization in (1).

To see this, let $N=1-(R-L^2)O$. For any $W,Q$ with $NW=LQ$, set $Z=LOW$, $G=\sqrt A\,OW$. Substitution of $W=LQ+(1-A-L^2)OW$ in $(OW)^*W+W^*OW=2(OW)^*OW$ gives
$$
 (Q-Z)^*(Q-Z)+Z^*Z+2G^*G=Q^*Q.                                \tag{2}
$$
Taking $Q=0$ shows $LOW=0$, so $OW=0$ and $W=0$. This proves invertibility of $N$. Take $Q=1$, $W=N^{-1}L$. Since $BR=L$, $BL=H$ and $R\Delta=LYB$,
$$
 BW=H(1-Z)+Z,\qquad
 [1-RO']W=L F,\qquad F=(1+YH)(1-Z)+YZ.
$$
Cancel $\det W$ and use $NW=L$ to get $\det[1-RO']=\det N\det F$. The column formed by $1-Z,Z$ is contractive by (2). Right multiplication of the block row $[1+YH,\ Y]$ by that column gives $E(F)\le E(1+YH)+E(Y)$. Applying $s^2\le e^{s^2-1}$ to each singular value of $F$ gives
$$
 |\det F|^2\le \exp(E(F)-\dim F)
     \le \exp(2\operatorname{ReTr}(YH)+E(YH)+E(Y)).
$$
Cyclicity and $KHK=R$ give the signed trace. Finally $2\operatorname{ReTr}(YH)\le E(Y)+E(H)$ and $E(YH)\le E(Y)$ for $0<h\le1$. The fourth root in (1) is essential. This calculation retains the $D=1$ contact and every exact zero mode.

The matrix steps are checked in [Split](WardTaperSplit.lean), [Regular](WardTaperRegular.lean), [Transport](WardTaperTransport.lean), [Compression](WardTaperCompression.lean), [Comparison](WardTaperComparison.lean), [Trace](WardTaperTrace.lean) and [Amplitude](WardTaperAmplitude.lean). The expression inside the first exponent before division by four is `expense`.

## 3. Monotonicity and a cap on the price of a further increase

For $0\le a\le b$ on the same field,
$$
 p_a\le p_b,\qquad b_i\le r_i a_i,\quad r_i\ge1
 \quad\Longrightarrow\quad p_b\le\sqrt{\prod_i r_i}\,p_a.           \tag{3}
$$
For strictly increasing entries use (2) with $L^2=\operatorname{diag}(b-a)$, $Q=1$. Here $R$ need not be positive. The determinant factor is $1-Z$, contractive by (2). Continuity after increasing every $b_i$ by $\eta\downarrow0$ covers equality. For $a>0$ factor
$$
  1-(1-A)O=A[1-(1-A^{-1})(1-O)].
$$
The complementary matrix satisfies the same circle identity. Comparing the reciprocal masses by monotonicity proves the upper bound. Apply it to $a+\eta,b+\eta$ and take the limit at zero. See [Order](WardTaperOrder.lean), [Monotone](WardTaperMonotone.lean), [Reciprocal](WardTaperReciprocal.lean) and [Cap](WardTaperCap.lean). Both inequalities integrate on the same gauge law. The upper bound cannot turn a zero mass into a positive one at finite $r_i$.


## 4. Individual displaced links, including the tails

Let $I$ be a nonempty, fixed set of positive links. Suppose the arrays agree off $I$. Write $d_e=\|U_e-V_e\|_{\rm op}$ in the fundamental representation and let $\ell(i,e)$ be the periodic graph distance from slot $i$ to the nearer endpoint of $e$. There are fixed constants $C_0,c>0$ such that for admitted endpoints
$$
 |\Delta_{ij}|\le\sum_{e\in I} J_{ie}J_{je}d_e,\qquad
 J_{ie}=C_0e^{-c\ell(i,e)}.                                       \tag{4}
$$
Here is the endpoint argument with separate $d_e$, as in [source 68, NP §1](../post100_actual_physical_source68_20261230/NP/U10-actual-admitted-overlap-local-link-perturbation-positive-tapered-site-mass-determinant-source-dec30.md). The Hermitian Wilson kernels $X,X'$ have gap $1/\sqrt2$ and uniformly bounded nearest-neighbor stencils on the whole closed support. At imaginary argument $it$, their inverses are bounded in norm by $(1/2+t^2)^{-1/2}$. Conjugation by $e^{c\,{\rm dist}(\cdot,y)}$ changes a stencil by at most $C(e^c-1)$ in both absolute row and column norms. Choose $c$ so this is below half the gap. The Neumann bound on the conjugated resolvent gives kernel bounds $C e^{-c\,{\rm dist}(x,y)}/(1+|t|)$. Use the difference of the two sign formulas
$$
 \operatorname{sign}X-\operatorname{sign}X'
 =-\frac1\pi\int_{\mathbb R}(X-it)^{-1}(X-X')(X'-it)^{-1}\,dt .
$$
This follows by symmetric integration on each real nonzero eigenvalue and the resolvent identity. The difference integral converges absolutely. Each link contributes finitely many signed endpoint entries of size at most $C d_e$ since the adjoint change has operator norm at most $2d_e$. The antiperiodic sign and chirality matrix cost no volume. This proves (4) for all allowed chords, with no admissibility condition along an interpolating field.

On the four-torus the number of sites or links in a shell of radius $k$ about an endpoint is bounded by $C(1+k)^3$ with spin and color multiplicities included for sites. Lift shortest periodic differences with a fixed tie choice and count integer shells. Thus $\sum_e J_{ie}J_{je}\le C_1$ uniformly. Put $u_i=(1-a_i)/h_i$. By Cauchy–Schwarz on (4) with weights $J_{ie}J_{je}$,
$$
 E(Y)\le C_1\sum_{e\in I} \left(d_e\sum_i J_{ie}u_i\right)^2.       \tag{5}
$$
This is the exact finite estimate of [Kernel](WardTaperKernel.lean), [Schur](WardTaperSchur.lean) and [Links](WardTaperLinks.lean), given the entry majorant. The geometric bound (4) is a paper argument.

Choose fixed $0<c_0<c$ and arbitrary link weights $0<b_e\le1$. At **every** site and on all its slots use
$$
 h_i=\max_{e\in I} b_e e^{-c_0\ell(i,e)}.
$$
The weights are chosen before integrating the fields. Then $\sum_i h_i^j\le C_j\sum_e b_e^j$ for $j=1,2$ by bounding the maximum by the sum after powering. Also $\sum_i J_{ie}u_i\le C/b_e$ by keeping the term of that $e$ in the denominator. Equations (1) and (5) yield
$$
 \boxed{p_a(U)\le e^{K(U,V)}p_{a'}(V),\qquad
        K(U,V)=C_2\sum_{e\in I}(b_e^2+d_e^2/b_e^2).}              \tag{6}
$$
$C_2$ is independent of the size, spacing, masks, mass and cutoff. In particular the finite change at singular starting fields costs no global inverse power. With $d_e\le\delta_e\le1$ and $b_e=\sqrt{\delta_e}$ for positive bounds, (6) costs $O(\sum_e\delta_e)$. The normalized estimate also needs $Z_{a'}/Z_a$. Choosing a new $h$ by looking at $U$ would require paying for that choice in this ratio.

## 5. Fixed translations and a field-dependent choice

Let $S$ be an event. Take a finite roster of fixed link translations $U\mapsto g_k U$ with corresponding profiles $h^k$. Suppose that for every $U\in S$ with $g(U)>0$ at least one $k$ gives
$$
 g(U)\le e^{-D_k}g(g_k U),\qquad
 \operatorname{expense}(U,g_kU;h^k)/4\le P_k .
$$
The first condition includes every changed collar factor. Sum the pointwise majorants from (1), integrate and use left invariance on the full product Haar. For $Z_{a'_k}/Z_a\le e^{M_k}$ this gives
$$
             \pi_a(S)\le\sum_k \exp(P_k+M_k-D_k).
$$
No measurable selector or inverse of the adaptive choice is used. One can take the finite link bound (5) for the cost, as in [Budget](WardTaperBudget.lean). See [Haar](WardTaperHaar.lean), [Cover](WardTaperCover.lean), [Gain](WardTaperGain.lean) and [Net](WardTaperNet.lean). The [conditional link argument](resampling.md) uses a different, injective map in each fiber. It has a volume factor in place of a roster count.
