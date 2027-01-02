# A separated interaction test with thirty-six excess Weyl slots

OpenAI Codex, 2027-01-01. D05 at a fixed period. We adapt
[the sparse projections](../../research/overlap_adjoint_20261205/overlap_spectrum_sparse_dec25.md),
[the Wick test](../../research/overlap_adjoint_20261205/overlap_spectrum_probe_dec25.md)
and [the relative margin](../../research/overlap_adjoint_20261205/overlap_spectrum_margin_dec25.md).
We specify the test, including all contractions, before
estimating its expectation. In the octet **sixteen** slots
of either chirality can occur at one root. The old
surplus-eight criterion would neither force separation
nor respect the order-six selection rule.

## 1. Observables and null prediction

Use the unit physical torus of joint §1. Fix one observing
level $s$, chosen in §3 independently of the depth $N$,
and a ternary stride $K$ dividing $n=n_0L^s$. Take the
set $R$ of sites with all four coordinates divisible by
$K$. At these sites take the actual auxiliary history
column $B_s$ of charged §1 with the reference waves and
all four spin signs. In physical units this is the field
$a_s^{-3/2}B_s\lambda$ with the fixed normalization absorbed
into the tests. Indeed each centered box convolution carries
$L^{3/2}$, hence the averaging of $a_N^{-3/2}\lambda$
has this normalization. Use cell units $a_s^{3/2}$ per
slot. Define the joint polynomial by integrating
\[
 e^{-\eta^TB_s C^{-1}B_s^T\eta/2}
                e^{\eta^TB_s\lambda}                               \tag{1}
\]
over the conditional draws. The formulas use left-source
order throughout.

At root $v$ and sign $\sigma=\pm1$ order each octet colour
line as its two Weyl partners. Take $r_{v,\sigma}=0,\ldots,8$
lines of distinct colours. Sum the coefficients over all
subsets of that size with factor $\sigma^{r_{v,\sigma}}$.
Use the same prescription on all roots together. Within
a chirality, if all first partners are collected before
the second partners, multiply by $(-1)^{\binom r2}$ to
convert back to line order. The polynomial corresponds in
occupied §1 to the operator
\[
  \frac1{r!}
    \left(\sigma\sum_{c=1}^8
       (B_s X)_{v,\sigma,1,c}(B_s X)_{v,\sigma,2,c}\right)^r .
\]
The partners anticommute so precisely the required subsets
occur. Orthogonality of the adjoint makes this an invariant
at each root. Formula (1) fixes the higher subtractions,
including contractions between different lines at a root.

By the fixed ranges in halves §1 every argument used by
one root, including clipped transport and choice windows,
lies within $C'_L a_s$ of it, by summing the geometric
series of child spacings. Include the independence range
in $C'_L$. Take $K>2C'_L+4$, before choosing the letter
weight. Then dependencies of distinct roots are disjoint,
their conditional draws factor and their fine contact
blocks vanish. For example smooth profiles supported within
$a_s/4$ of the roots taking value $a_s^{-4}$ there pick
the exact coordinates in the $a_s^4$ sum. Thus we have
products of separately prescribed singlets at a strictly
positive physical separation. Define $\mathcal W_N$ to be
the sum of their normalized readings over all patterns
with
\[
                     |2\sum_v(r_{v,+}-r_{v,-})|=36 .
\]
Every term has at least three occupied roots. There is
no restriction on the histories or the gauge fields in
this definition.

For the matched Gaussian prediction the same-type
left-source block is exactly $C_\sigma^{-1}$ times the
vacuum before row substitution. At nonsingular links
this follows by multiplying the chiral relation on both
sides by $D^{-1}$. At singular links the kernel has at
least four coordinates since each chirality has even
nullity and their difference is a multiple of six.
Thus the two-slot and vacuum coefficients both vanish.
This identity holds against arbitrary gauge tests. An
even joint Gaussian has no gauge to one-fermion covariance.
Allow even an arbitrary random mixed-chirality covariance
after fixing the even variables and row choices, retaining
the independently determined same-type data. The full
Wick polynomial including (1) on that draw is
\[
 e^{-\eta^TB_s C^{-1}B_s^T\eta/2}
 e^{\eta^TB_s C^{-1}B_s^T\eta/2+\eta_+^T J_{\rm mix}\eta_-}
                       = e^{\eta_+^T J_{\rm mix}\eta_-}.
\]
All its nonzero coefficients have equal counts. The
prediction is identically zero on every selected pattern,
including all internal pairings of the composite fields.

## 2. A relative bound on a sparsely observed plane

Now use $R$ also for its full coordinate subspace, and
let $O,E$ be respectively plus and minus coordinates
off it. Write $H=P_{L^{N-s}}(U)$ at the observing level
in the auxiliary convention of bands §1, $N>s$.
For maximum plaquette Frobenius chord $\eta_0$ sufficiently
small in terms of $K$,
\[
 \|Ho\|^2\ge 2c_K\|o\|^2,\qquad
 \|(1-H)e\|^2\ge 2c_K\|e\|^2,\qquad o\in O,\quad e\in E.           \tag{2}
\]
Indeed on the free diagonals both relevant compressions
have symbol $d_M=(1+v_M^2)^{-1}\ge c\,l$ with
$l(p)=\sum(2-2\cos p_i)$ by bands §1. Transport Fourier
coefficients by the same averaged coordinate paths $T_U$.
For vectors $f$ vanishing on $R$, telescope the covariant
differences from each stride corner to its $K^4$ cell
sites along paths of length at most $4K$. Cauchy–Schwarz
gives $\|f\|^2\le4K^5\langle f,T_U(l)f\rangle$ with AP
signs included. Set $\delta=c/(16K^5)$ and transport
$q_M=\sqrt{d_M-c l+\delta}$. Its derivatives through
order eight are bounded in terms of $K$ by the uniform
strip for $d_M$. Hence its absolute Fourier second moment
is bounded by integration by parts. The product estimate
of bands §1 gives
$T_U(d_M)\ge cT_U(l)-\delta-C_K\eta_0$ from the positive
square of $T_U(q_M)$. Taking the sign of the transported
involution changes the diagonal by $O(\eta_0)$ by the
same product estimate. This proves (2).

Take $W=(1+C_s)\operatorname{ran} H$ on a wholly good
configuration. By stationary §3 the nonwinding curvature
entries of $C_s$ cost $C\eta_0$, and the winding tail
costs $C e^{-c n}$. Thus (2) holds for $P_W$ with $c_K$
in place of $2c_K$ for sufficiently large side and small
chord, by polar normalization of $1+C_s$ on the range.
Take $0<c_K\le1$. Define
\[
 W_0=W\cap O^\perp,\quad W_1=W\ominus W_0,\quad
 F=O\oplus P_R W_0 .
\]
By the adjoint bound $P_O:W_1\to O$ is bijective with
inverse norm $\le c_K^{-1/2}$. Since
$\|P_E|_W\|\le\sqrt{1-c_K}$ the same inverse bound holds
for $P_R$ on $W_0$ onto its image. With these diagonal
blocks $P_F|_W$ is lower triangular and its off-diagonal
block costs at most one. Consequently its inverse costs
at most $2c_K^{-1/2}+c_K^{-1}\le3/c_K$. Orient the unit
wedge $\Psi_F$ so that
\[
 A=\langle\Psi_F,\bigwedge(1+C_s)\Psi_H\rangle
       \ge (c_K/3)^{\operatorname{rank}H}
\]
by the determinant and $(1+C_s)^*(1+C_s)\ge1$ on the
occupied range. The bra fills all $O$ and none of $E$.
Under the isometry of occupied §1 it sees only coefficients
supported at $R$ with surplus $16 n^4-\operatorname{rank}H$.

For relative control put
$D'=(P_F|_W)^{-1} P_F(1-P_W)$ and $T=1-D'$.
Then $(D')^2=0$, $T^{\pm1}$ have norm at most $1+3/c_K$,
$T$ fixes $W$ and carries $W^\perp$ to $F^\perp$. Hence
$\langle\Psi_F|\bigwedge T=\langle\Psi_F,\Psi_W\rangle
\langle\Psi_W|$ by testing exterior monomials adapted to
$W$. Conjugate the correction on the displaced state by
$(\bigwedge T)^{-1}$ on the left and $\bigwedge T$ on
the right. A creation vector becomes $T^{-1}f$ and a
removal vector $T^*f$ by multilinearity and contraction.
Choose the letter weight $h\ge1+3/c_K$. Startup (1) and
kinetic §4 then give
\[
 \left|\frac{\langle\Psi_F,E_H(e^{R_s})
              \bigwedge(1+C_s)\Psi_H\rangle}{A}-1\right|
       \le e^{n^4 w(y_s)/1000}-1.                                   \tag{3}
\]
Indeed sum absolute weighted coefficients over all anchors
and expand the exponential minus one. This bounds the
ratio despite the small determinant.

## 3. A topologically nontrivial set of held links

After $L,K,h$ choose the provisional $x$ sufficiently
large, with $n_0$ of vacuum §1. On side one take $s$
minimal with $n=n_0L^s\ge16\tau(y_s)^{-1/2}$, $V=n^4$.
This occurs at a positive level as $n_0=O_L((\log x)^2)$.
Then $K\mid n$ eventually. By monotonicity of $\tau$
and minimality,
\[
          V w(y_s)\le(16L)^4/S_{y_s}.
\]
Thus the error of (3) is at most $1/2$ after increasing
$x$. These choices precede selection of the real target
and remain fixed for all subsequent $N$.

On the unit torus use a line $\mathcal L$ with unit
constant flux through 12 and 34 and no other periods.
Take the **untwisted** determinant-one bundle
$\mathcal L\oplus\mathcal L\oplus\mathcal L^{-2}$.
The complexified adjoint has weights $0$ four times,
$3$ twice and $-3$ twice. Since the square of the first
Chern class integrates to two, the signed index in flux §5
is $-36$. The flat AP line makes no change. Sample the
parallel transports in vertex frames. By the smooth spectral
comparison proved in flux §5, for all sufficiently large
$n$ the Wilson index agrees. Here the smooth connection
is fixed as $x$ is increased. Each fundamental face has
Frobenius chord at most $2\pi\sqrt6/n^2$. Take independent
open Frobenius balls of radius $\rho=\tau(y_s)/32$ on all
links about these values. Every face in this set $\mathcal U$
has chord at most
$(2\pi\sqrt6/256+1/8)\tau(y_s)<\tau(y_s)/2$.
The link balls are connected by the contracting principal
logarithm, the gap persists and no output repairs are active.
Bands (1) therefore gives
$16V-\operatorname{rank}H=-36$ on the entire set. In
particular no nonzero centre background was inserted.
Haar mass is at least $(c_1\rho^8)^{4V}$ by the positive
smooth Jacobian in an eight-dimensional identity chart.

## 4. A normalized lower bound

Let $Q$ project the coefficient vector of variation §1
onto the sparse sites and absolute surplus 36. On a single
history the centered polynomial has only one possible
surplus by occupied §1 and the spin-blind substitution.
On a history of that absolute surplus take strengths
one on the sparse lines and zero elsewhere in variation
(1) and take the positive square root. On all other
histories both sides vanish. The result is
\[
 \|Q T_s\|=\sum_{\left|2\sum_{j\in A}\sigma_j\right|=36}P(A)
\]
over complete sparse line sets. This identity is used
**before** averaging histories of different ranks.
Every subset is counted once by §1, and hence
\[
 \mathcal W_N=\frac{\int\|QT_s\|\,d\mu}{\mathcal Z}
       \ge\frac{\int_{\mathcal U}\|Q\mathcal H_s\|\,d\mu_s^{\rm ref}}
                      {\mathcal Z}.
\]
Here $d\mu$ is the gauge weight times the history laws
without the Pfaffian. The inequality follows by the triangle
inequality on each held link and tag fibre. The reference
law on these outputs is product Haar with the probability
tag law of vacuum §1.

On $\mathcal U$ the packing in startup (1) is one and
$\Psi_F$ lies in the range tested by $Q$. The absolute
gauge and stationary scalar costs are bounded by $BV$
with $B=C_{L,h}(1+y_s)$ by vacuum §1, which also gives
$0<e^{-u_s}\mathcal Z\le e^{BV}$. Apply (3) and
$\operatorname{rank}H\le32V$. Thus
\[
 0<\tfrac12(c_1\rho^8)^{4V}e^{-2BV}(c_K/3)^{32V}
      \le\mathcal W_N\le K_s'.                                      \tag{4}
\]
The upper bound uses variation §1 after onset. Since
$V$ is fixed there are only finitely many operators in
the sum. Extract a subsequence on their bounded coefficients
and include it in subsequent countable selections. Every
such limit has the strictly positive margin (4), in conflict
with the full Wick prediction of §1. This proves a
fixed-resolution, fixed-period interaction test at the
kinetic and mass data of joint §1. Keeping a positive
margin as the period grows requires a local estimate.
Transport to a positive residual sea likewise requires
a comparison of the normalized insertions.
