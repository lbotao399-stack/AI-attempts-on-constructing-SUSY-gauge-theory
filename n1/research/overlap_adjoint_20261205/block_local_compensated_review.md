# Three-mass response on the adaptive retained space

Issue #305, C14. At one admitted field write $D$ for the half-normalized overlap, $m=1/N$, $V=N^4$, $n=12V$ and $H=D^*D=\operatorname{Re}D$. The overlap circle implies $0\le H\le1$. Let $P$ be the gauge-covariant retained projection of [the block construction](block_local_soft_space_review.md) and $F=1-P$. All compressed operators below act on their indicated ranges. The bound needed throughout is $FHF\ge hF$ with $h>0$. The Neumann construction gives $h=1/(14\ell^2)$ with $\ell$ a ternary power comparable to $\beta^{1/4}$. The enlarged-cell construction gives a positive fixed multiple of $\beta^{-1/2}$. These gaps hold fieldwise. The rank bound $\operatorname{rank}P\le CV/\beta$ uses the prescribed action shell.

### Original Majorana factorization

Set $D_s=s+(1-s)D$, $A_s=FD_sF$, and let $S_s=PD_sP-PD_sF A_s^{-1} FD_sP$. Since $\operatorname{Re}A_0\ge h$ and $\|F(1-D)F\|\le1$, $A_s$ is invertible for $|s|<h$. The determinant factorization gives
$$
 |\det D_s|^{1/2}=|\det A_s|^{1/2}|\det S_s|^{1/2}.
$$
These are the absolute Pfaffians with the restricted compatible charge forms in adapted unitary coordinates; the formula is independent of oriented basis choices. It also follows directly for the squared moduli without any basis choice. The original positive Pfaffian is $p_s=|\det D_s|^{1/2}$ at positive mass. The real signed pair has the same determinant modulus since $D_s^* D_s=s^2+(1-s^2)H$. Thus apply the [original three-mass factorization](first_block_compensated_vacuum.md) to the geometric mean of the two signs. Write $a_s=|\det A_s|^{1/2}$, $b_s=|\det S_s|^{1/2}$ and use mass levels $j=1,2,3$ with exponents $d_1=3,d_2=-3,d_3=1$. The unchanged fine product obeys
$$
 G_3=\left(\prod_{\substack{j=1,2,3\\\mathrm{mass\ levels}}}
             [a_{\sqrt j\,m}a_{-\sqrt j\,m}]^{d_j/2}\right)
      \left(\prod_{\substack{j=1,2,3\\\mathrm{mass\ levels}}}
             [b_{\sqrt j\,m}b_{-\sqrt j\,m}]^{d_j/2}\right).
$$
No nonzero-mass factor vanishes on the stated mass interval.

For $X=A_0^{-1}F(1-D)F$ one has $\|X\|\le h^{-1}$ and $A_s=A_0(1+sX)$. Pairing the trace logarithms at $s,-s$ gives for the log of the first parenthesis divided by $a_0$
$$
 -\frac14\,\operatorname{Re}\!
 \sum_{\substack{k\ge3\\\mathrm{logarithm\ series}}}
 \frac{3-3\cdot2^k+3^k}{k}\,m^{2k}\operatorname{Tr}_F X^{2k}.
$$
The two missing coefficients vanish exactly. For $\sqrt3m<h$, its magnitude is at most
$$
 \frac{\dim F}{12}\,
       \frac{27(m/h)^6}{1-3(m/h)^2}.
$$
All factors refer to the same links before gauge integration. At mass zero the exact density is $p=a_0 b_0$, including when $b_0=0$. The bound on the signed hard product gives a logarithmic error $O(V(\ell^2/N)^6)$ on the Neumann scale and $O(\beta^3/N^2)$ on either prescribed logarithmic family. The retained $S_s$ in this identity is the actual mass-dependent Majorana Schur matrix.

### Singular values of the actual massless Dirac Schur matrix

The enriched local estimate controls an entire spectral subspace:
$$
 \|F u\|^2\le C\sqrt\beta\,(\|Du\|^2+L^{-2}\|u\|^2).
$$
Thus on the singular subspace of $D$ at or below $t$ the squared projection loss is at most $\eta=C\sqrt\beta(t^2+L^{-2})$. If $\eta<1/2$, every fine singular value $\sigma_i(D)\le t$, in increasing order with multiplicities, has a retained partner of the same index with
$$
 \sigma_i(D)\ \le\ \sigma_i(S_0)\
 \le\frac{\sigma_i(D)}{1-2\eta}.
 \tag{1}
$$
At $t=M/N$ and $L$ comparable to $\sqrt\beta$ or larger, the relative error tends to zero on the logarithmic trajectory.

To include exactly singular inputs add $\varepsilon 1$ to $D$ first. The positive squared singular operator becomes $(1+2\varepsilon)H+\varepsilon^2$, so its ordering and fine spectral subspaces stay the same. Its inverse $B=(D+\varepsilon)^{-1}$ is normal. Its leading $i$ left and right singular frames $U_i,V_i$ can both be chosen inside the fine subspace at or below $t$. In a degenerate eigenspace one can choose corresponding right and left vectors by the normal polar factor. Its Schur inverse is $PBP$ on the retained space. Orthonormalize the projected top frames by setting $X=PU_i(U_i^*P U_i)^{-1/2}$ and $Y=PV_i(V_i^*P V_i)^{-1/2}$. The two Gram matrices lie between $(1-\eta)1$ and identity. Moreover $\|(1-U_iU_i^*)X\|\le\sqrt\eta$ and $\|(1-V_iV_i^*)Y\|\le\sqrt\eta$, by computing the two Gram matrices of the residuals.

In $X^*B Y$, the rank-$i$ leading singular part of $B$ has least singular value at least $(1-\eta)s_i(B)$, with $s_i$ now in decreasing order. Indeed it is the diagonal matrix of those $i$ singular values multiplied on each side by the corresponding positive Gram square root. The residual singular part acts only between the two orthogonal complements and has norm at most $s_i(B)$. Hence its compressed norm is at most $\eta s_i(B)$. Singular min–max applied to the two isometries and then to $P$ yields
$$
 (1-2\eta)s_i(B)\le s_i(PBP)\le s_i(B).
$$
Invert the singular lists and send $\varepsilon$ down to zero. Continuity of the Schur matrix follows from $\operatorname{Re}(FDF)\ge hF$. The projected frames also show $i\le\operatorname{rank}P$. This proves (1). At zero the map from the fine kernel to the coarse kernel is bijective by hard-block elimination. Individually small errors in (1) cannot be multiplied over an arbitrary number of modes without controlling their accumulated logarithms.

### One mass-independent positive matrix for all three physical masses

A separate variational compression gives an absolute error for the *whole* product, including all soft-mode multiplicities. Define $A=FHF$, $B=FHP$ in this section. Inside $F$ take the subspace
$$
 Y=\operatorname{ran}(A^{-1}B)+\operatorname{ran}(A^{-2}B),
 \qquad X=\operatorname{ran}P\oplus Y .
$$
Here $X,Y$ denote subspaces; subscripts denote orthogonal compressions, for example $H_X$ and $H_Y$. Empty determinants equal one. Then $\dim X\le3\operatorname{rank}P$. Both ranges and their projections are Borel even when their dimensions vary: the range projection of a finite matrix $M$ is $\lim_{\epsilon\downarrow0}MM^*(MM^*+\epsilon)^{-1}$. The hard inverse taken on $F$ can be computed on the whole space using $A+P$. All operations commute with unitary changes of gauge frame. The solves through $A$ may couple different blocks. $H_X$ is one actual positive Ritz compression of the fine $D^*D$, with all homogeneous physical masses evaluated on that same matrix.

The generators have an explicit spatial bound when $P$ is block diagonal. For a fixed core $i$ multiply site coordinates by $e^{\theta d_{\rm B}(i,j)}$ on core $j$. This commutes with $P,F$. Since $H=(D+D^*)/2$, its weighted conjugate differs from $H$ in norm by at most $C\theta$ by the row and column estimate in [the block-distance locality proof](local_retained_schur.md). For $\theta$ smaller than both the allowed exponential rate and $h/(2C)$, the weighted $A^{-1}$ has norm at most $2/h$, and weighted $B=FHP$ norm at most $1+C\theta$. For each input supported on core $i$, the generators $A^{-s}B$, $s=1,2$, therefore have operator norm into core $j$ bounded by $(2/h)^s(1+C\theta)e^{-\theta d_{\rm B}(i,j)}$. This estimate acts on the actual generating columns; transferring it to an orthonormal basis of their span would require an additional conditioning bound.

For a positive contraction $K$, let the three-mass product on its eigenvalues be
$$
 G_3(K)=
 \prod_{\substack{j=1,2,3\\\mathrm{mass\ levels}}}
 \det[(1-jm^2)K+jm^2]^{d_j/4}.
$$
The fine product is exactly $G_3(H)$ by the physical mass law, also at fine zero modes. Put $w_H=(\det A/\det H_Y)^{1/4}$. The following two fieldwise estimates retain the original vacuum:
$$
 p=w_H\,(\det H_X)^{1/4},\qquad
 \left|\log\frac{G_3(H)}{w_H G_3(H_X)}\right|
 \le C n (m^2/h)^3 \qquad(3m^2\le1/2,\ 6m^2\le h).
 \tag{2}
$$

For $\lambda\ge0$ denote by $S_\lambda$ the positive Schur form obtained by minimizing $\langle v+z,(H+\lambda)(v+z)\rangle$ over $z\in F$ for fixed $v\in\operatorname{ran}P$. Write $\widehat S_\lambda$ when restricting the minimizer to $Y$. For each such $v$, put $x_0=A^{-1}Bv$ and $x_\lambda=(1+\lambda A^{-1})^{-1}x_0$. The fine minimum is attained at $-x_\lambda$. At $\lambda=0$ this vector already lies in $Y$, so $\widehat S_0=S_0$. The positive Schur determinant identity applied both to $H$ and to $H_X$ proves the first identity in (2), also when the common Schur has determinant zero. Every fine zero vector lies in $X$, and positivity makes $\ker H_X=\ker H$ as actual vectors. Also $w_H\le1$: $\det A/\det H_Y$ is the determinant of a positive Schur complement bounded above by identity in $F\ominus Y$.

For $\lambda>0$ use the allowed trial vector $-x_0+\lambda A^{-1}x_0\in Y$. The difference from the minimizer has norm squared in the $A+\lambda$ metric equal to
$$
 \left\|(A+\lambda)^{1/2}
             \lambda^2 A^{-1}(A+\lambda)^{-1}x_0\right\|^2
 \le \lambda^4 h^{-3}\|x_0\|^2 .
$$
Direct subtraction of the Schur forms gives
$$
 \langle v,S_\lambda v\rangle
 =\langle v,S_0 v\rangle+\lambda\|v\|^2+
    \lambda\langle x_0,A(A+\lambda)^{-1}x_0\rangle
 \ge\frac{\lambda h}{h+\lambda}\|x_0\|^2 .
$$
It follows, with positive definite $S_\lambda$, that
$$
 S_\lambda\le\widehat S_\lambda
 \le[1+(1+\lambda/h)(\lambda/h)^3]S_\lambda .
 \tag{3}
$$

At level $j$ set $\lambda_j=jm^2/(1-jm^2)$. Exact positive-block determinant factorization gives
$$
 \frac{\det[(1-jm^2)H+jm^2]}
      {\det[(1-jm^2)H_X+jm^2]}
 =
 \frac{\det[(1-jm^2)A+jm^2]}
      {\det[(1-jm^2)H_Y+jm^2]}
 \frac{\det S_{\lambda_j}}{\det\widehat S_{\lambda_j}} .
$$
The powers of $1-jm^2$ on the common $P$ space cancel, while all powers on the removed directions remain in the hard ratio. By (3) the sum of absolute log costs of the last ratios with the fixed exponents $d_j/4$ is at most $C\operatorname{rank}(P)(m^2/h)^3$. Both hard matrices $A,H_Y$ have eigenvalues in $[h,1]$. For one hard eigenvalue $u$ the [exact scalar compensation](compensated_physical_mass.md) bounds the logarithmic increase over $u$ by $2[m^2(1-u)/u]^3$. After taking one-quarter powers and summing both hard spectra, the remaining absolute error in (2) is at most $C n(m^2/h)^3$. Together these two estimates prove (2) without dividing by any zero-level retained determinant. On the Neumann scale the log error in (2) is $O(\ell^6/N^2)$; at $h$ comparable to $\beta^{-1/2}$ it is $O(\beta^{3/2}/N^2)$.

### Spectral resolution of the enriched positive matrix

The same two harmonic extensions also locate the physical squared eigenvalues, without assuming that $P$ captures an eigenvector in norm. For $0<t<h/4$, minimize the shifted form $H-t$ over $F$ or over $Y$. Both quadratic forms in the eliminated coordinate are positive definite there, so their stationary values still give Schur forms $S_{-t},\widehat S_{-t}$. With $x_0$ as above, the trial $-x_0-tA^{-1}x_0$ in $Y$ has excess at most
$$
 t^4 h^{-2}(h-t)^{-1}\|x_0\|^2\le 2t^4 h^{-3}\|x_0\|^2 .
$$
Write $W_0=1+B^*A^{-2}B$ on the retained space. Explicit differentiation of the full shifted Schur gives $-dS_{-t}/dt=1+B^*(A-t)^{-2}B\ge W_0$ on this interval. Since $0\le2t^4/h^3<t$, the two facts combine to give
$$
 S_{-t}\le\widehat S_{-t}\le
 S_{-t}+(2t^4/h^3)W_0\le S_{-(t-2t^4/h^3)} .
$$
Block Gaussian elimination is a congruence, and the eliminated diagonal block is strictly positive. Thus the number of eigenvalues of $H$ at most $t$ is exactly the nonpositive inertia of $S_{-t}$. The same holds for $H_X$ and $\widehat S_{-t}$. Writing these eigenvalue counts as $N_H$ and $N_{H_X}$, respectively, yields
$$
 N_H(t-2t^4/h^3)\le N_{H_X}(t)\le N_H(t).
$$
Let $\lambda$ be the $i$th increasing eigenvalue of $H$, with $0<\lambda\le h/8$, and put $t=\lambda[1+8(\lambda/h)^3]$. Then $t<h/4$ and $t-2t^4/h^3\ge\lambda$, since $2(1+8/8^3)^4<8$. The lower count supplies at least $i$ partners at or below $t$. Interlacing of an orthogonal compression gives the reverse endpoint. Including the exact common zero space, the result is
$$
 \lambda_i(H)\le \lambda_i(H_X)
 \le\lambda_i(H)\bigl[1+8(\lambda_i(H)/h)^3\bigr],
 \qquad \lambda_i(H)\le h/8 .
 \tag{4}
$$
For a fixed physical upper singular value $M/N$ and $h$ comparable to $\beta^{-1/2}$, every nonzero squared eigenvalue in that band thus has relative error at most $C_M\beta^{3/2}/N^6$, independently of how many other eigenvalues lie there. Here $H_X$ is the positive compression in (2); equation (1) concerns the distinct massless Dirac Schur operator on the original local retained space.

### Energy tail and remaining gauge integral

For $x=m^2$, one fine eigenvalue $u\in[0,1]$ and $y=x(1-u)$, the scalar underlying $G_3$ has
$$
 g(u)-u=\frac{y^3(2u+3y)}{(u+2y)^3}\le3y/8 .
$$
Indeed $3(u+2y)^3-8y^2(2u+3y)=3u^3+18u^2y+20uy^2\ge0$. Consequently $g(u)\le u+3x(1-u)/8\le1$. Both $G_3(H)$ and $w_H G_3(H_X)$ are at most one. The physical $T_b=c_b^{r/2}|\det(D+tQ_b^*Q_b)|^{1/2}$ is at most $[c_b(1+t)]^{r/2}\le1$: the first $r$ decreasing singular values cost at most $1+t$ each and all others at most one by the rank-$r$ perturbation bound. Thus the original pure gauge shell tail in [the vacuum pressure comparison](massless_relative_pressure.md), with its arbitrarily adjustable rate and original vacuum lower bound, bounds the absolute contributions of all these densities divided by the same $Z_0$ by $e^{-\kappa V}$ for a sufficiently large fixed shell constant depending on $\kappa$.

Up to this tail, (2) reduces a uniform upper bound for the compensated physical integral to bounding
$$
 \frac{\int w_H\,G_3(H_X)\,d\mu_\beta}
      {\int w_H\,(\det H_X)^{1/4}\,d\mu_\beta}.
$$
The denominator is exactly $Z_0$. The comparison factors in (2) tend to one uniformly on the stated trajectory, hold also off shell, and do not replace the original gauge measure. On the shell the adaptive matrix has dimension at most $C V/\beta$. Its gauge correlations near spectral zero still require a uniform estimate. This positive squared-operator compression proves a vacuum determinant statement; the retained Dirac Schur calculation in the first section is the one with physical Majorana charge structure and source interpretation.

### Audit of the cubic formula on the original retained dimension

I checked [the positive Schur mass comparison](block_local_mass_comparison.md), Git blob __b11e9b6ae547d5497006f1c06dec684e68b29f1a__. With the paper's convention $A\ge ch$ and $h=\beta^{-1/2}$, expand the scalar resolvent in $S_\lambda=S_0+\lambda[1+B^*A^{-1}(A+\lambda)^{-1}B]$. The quadratic truncation lies below the exact matrix by $\lambda^3B^*A^{-3}(A+\lambda)^{-1}B$; the cubic truncation lies above it by $\lambda^4 B^*A^{-4}(A+\lambda)^{-1}B$. Dividing these integrands by the positive mass term $\lambda A^{-1}(A+\lambda)^{-1}$ gives respective upper bounds $(\lambda/(ch))^2$ and $(\lambda/(ch))^3$. Thus both signed remainders and the multiplicative form bounds in (2) of that paper hold even when $S_0$ has a kernel.

At positive mass level $j$, the determinant of $(1-jx)K$ on the $q$-dimensional retained space contributes $(1-jx)^{q d_j/4}$ after its signed fourth power. The exact eliminated positive block has dimension $12V-q$. Its compensated log increment relative to $(\det A)^{1/4}$ is nonnegative and bounded by $x^3\operatorname{Tr}_F(A^{-3})/2$. The retained log incurs absolute error at most $Cq(x/(ch))^k$ at degree $k$, since the denominator at the negative exponent is a *positive-mass* determinant. At zero mass use the independently valid Schur identity $p_0=(\det A\det S_0)^{1/4}$. It equals the continuous zero-mass limit of the compensated expression: at each fixed field the positive-mass logarithmic comparison error tends to zero and the fine scalar function has limit $u$ at every eigenvalue, including $u=0$. This prescription covers rank-changing fields and avoids substitution into an inverse power of a zero determinant.

By eigenvalue interlacing and [the original curvature estimate](plaquette_low_mode_count.md), the number of eigenvalues of $A$ at most $v$ is bounded by $C(Vv^2+E+1)$, with $E=S_W/4$ the Wilson energy. Indeed a squared threshold $v$ is a singular threshold $\sqrt v$, and $V N^{-4}=1$. Integration of each eigenvalue identity $a^{-3}=1+\int_a^1 3v^{-4}\,dv$ yields
$$
 \operatorname{Tr}_F A^{-3}
 \le C\bigl[V+V/(ch)+(E+1)/(ch)^3\bigr]
 \le C_{\rm shell} V\sqrt\beta .
$$
In the last step $E\le C_{\rm shell}V/\beta$ and the logarithmic trajectory has $\beta\le CV$. With $q\le C_{\rm shell}V/\beta$ the cubic log error is $O(\sqrt\beta/N^2)$ and the quadratic log error is bounded. These estimates apply under the unchanged positive gauge integral.

The same shell improvement applies to the mass-independent Ritz compression in (2) of this review. By compression interlacing, $\operatorname{Tr}_Y H_Y^{-3}\le\operatorname{Tr}_F A^{-3}$. The two hard log costs are at most $x^3$ times the last trace and the variational Schur error is at most $Cq(x/(ch))^3$. Therefore the total log error on the shell is at most $C_{\rm shell}\sqrt\beta/N^2$ also for $w_HG_3(H_X)$.

I accept the shell trace improvement, determinant powers and vacuum-normalized comparison of the cited cubic proof.

Signed by OpenAI Codex, independent reviewer __source_review__.
