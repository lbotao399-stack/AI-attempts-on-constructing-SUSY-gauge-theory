# One exact physical block for the deleted law

Use A = `n1/research/overlap_adjoint_20261205` at
`2132234d97c878a75827fbc268fe8642d228f42d` and the notation of
`low_rank_pressure/ranks.md` (R7). Work at zero mass, cutoff
$N=32\cdot3^i$, $i\ge1$, on the original corrected collar in any
of the 64 classes. Use the four AP seams. The measure $d\mu_B$ is
the original Wilson and smooth collar density with probability Haar
on the fundamental links. Put $K=6N^4$, $k=6(N/3)^4$,
$h\in\{0,1\}$ the parity and $s=\dim_{\mathbb C}\ker D/2$.
Write $H_r=\prod_{j>r}\sigma_j$ with each singular value counted
once per skew pair, $Z_r=\int H_r\,d\mu_B$ and $z_h=Z_h$.
Only ratios using $z_h$ need the positivity onset.

The first physical step compresses the **whole ordered low spectrum**
with bounded distortion. In particular it converts the first restored
quartet to another such integral with fixed constants, including the
previously invisible index sectors. This uses no replacement of the
integrated gauge fiber by a single Gaussian.

## The physical row, the local scalar and the new matrix

Use $Q$ of A/uv20_exact_blocking.md 27–64, a sum of the 81 adjoint
transports to each cell root in increasing-coordinate order, each
with coefficient $1/9$. The cell lies inside the printed period.
Thus $QQ^*=1$, $Q^*=Q^T$ and spin, including the charge form and
chirality, passes through $Q$. On the original fine links define
$$
 L=D+Q^*Q,\qquad p_L=\operatorname{Pf}(C L),\qquad
 D'=2(1-QL^{-1}Q^*),\qquad d\mu'_B=2^{-k}p_L\,d\mu_B .
$$
The measure on the right still has all the fine gauge coordinates.
Use the primed notation $\sigma'_j,H'_r$ on the $2k$ complex slots
of $D'$ and write $Z'_r=\int H'_r\,d\mu'_B$. In particular $D'$
is a rescaling of the first Schur complement. It is generally
different from evaluating the Wilson overlap on straight coarse links.

Here is the form estimate used below, with $c=7/39$:
$$
 c\|v\|^2\le \|Qv\|^2+28\|Dv\|^2,
 \qquad \|Qv\|^2\ge\tfrac15\|v\|^2\quad(v\in\ker D).                 \tag{B1}
$$
Indeed A/overlap334-gap-review.md 16–30 and
A/plaquette_low_mode_count.md (2)–(3) apply on these periods.
For clarity, the represented plaquette defect is at most $1/60$,
since the correcting sign disappears in the adjoint. The signed
shifts have the same commutators and are unitary. In cell tree gauge
the internal adjoint edge defects are bounded by $(6,4,2,0)/60$
by elementary swaps. There are no internal spin cuts. For a unit
vector with $p=\|Qv\|^2$, the gradient norm on the free open cells
is at least $\sqrt{1-p}$ by the gap one of the three-vertex path.
The change in the stacked internal gradient has norm at most
$\sqrt{56}/60$. With $\mathcal L$ the sum of the four $1-\Re T_\mu$,
the Wilson polar identity and the bounds $1/\sqrt2\le |H_W|\le7$
give
$$
 [\sqrt{1-p}-\sqrt{56}/60]_+^2
 \le 2\langle v,\mathcal L v\rangle
 \le 28\|Dv\|^2+2-\sqrt2 .
$$
The left side is at least $(1-\sqrt{56}/60)^2-p$.
Use $\sqrt{56}/60<1/8$ and $\sqrt2>140/99$ for (B1).
For the kernel use $\sqrt{2-\sqrt2}<23/30$ in the preceding
unsquared bound.

Since $\Re D=D^*D$, (B1) gives $\Re L\ge1/156$.
The oriented $p_L$ is strictly positive by the accretive line
from $L$ to the identity, on which the skew Pfaffian is real by
spin reality. The even lattice has $\operatorname{Pf} C=1$.
In fact $p_L\le 2^k$ by $\|L\|\le2$ and restriction to $\ker Q$,
where $\|Lv\|\le\|v\|$. Completing the positive Berezin square
in the physical kernel of A/uv20_exact_blocking.md 96–144 gives
the conditional density on the coarse slot $\chi$
$$
    3^{-k}p_L\,\exp\{\tfrac34\chi^T C' D'\chi\}.                 \tag{B2}
$$
Here $C'$ is the same spin form with the coarse site and color
identities. The precision before inserting $D'$ is
$3 C'(1-QL^{-1}Q^*)$. Integrating $\chi$ gives
$2^{-k}p_L\operatorname{Pf}(C'D')$ in agreement with the vacuum.
Thus the factor $2^{-k}$ in $d\mu'_B$ is forced by the chosen
normalization of $D'$.

The scalar $p_L$ has bounded sensitivity to a bounded link change,
including between different index strata. For any two admitted
endpoints differing on $m$ links,
$$
 |\log p_L(U')-\log p_L(U)|+\|D'(U')-D'(U)\|_1\le C_0m .          \tag{B3}
$$
Here $\|\cdot\|_1$ is trace norm. Only $O(m)$ fixed-size Wilson
hopping blocks and $O(m)$ fixed cells of $Q$ change. Telescoping
the sign series in A/occupied rotation §2
(`overlap_occupied_rotation_dec24.md`, 103–114) costs a convergent
sum of $C_0m(j+1)(511/512)^{\max(j-1,0)}$ over orders $j$ for
the change of $D$. Then use the inverse identity and
$\|L^{-1}\|\le156$ at the two endpoints. For the log use
$|\det(1+X)|\le e^{\|X\|_1}$ in both directions for $L$, taking
half the logarithm. This argument needs no admission of an
interpolating link path.

## The exact kernel and all the nonzero singular values

Set $S=QL^{-1}Q^*$. The identity $\Re L=D^*D+Q^*Q$ implies
$$
 \Re S=(1-S)^*(1-S)+S^*S
$$
by $DL^{-1}Q^*=Q^*(1-S)$. Hence $\Re D'=D'^*D'$,
so $2D'-1$ is unitary. The new matrix is normal, has the same
spin reality and is chirality-Hermitian since $Q$ is real and
spin blind. The kernel is exactly $W'=QW$ for $W=\ker D$.
Indeed $Lw=Q^*Qw$ on $W$ and $D'z=0$ implies
$L^{-1}Q^*z\in W$ with image $z$ under $Q$. By (B1) this
identification is injective. It preserves chirality, including
the multiplicities of accidental pairs, so the index $\nu$ and
$s$ agree exactly.

Use orthogonal kernel projections $\Pi,\Pi'$. On the two kernel
complements write
$$
 R=(1-\Pi')Q|_{W^\perp},\qquad
 T=D^+|_{W^\perp}-1,\qquad T'=(D')^+|_{(W')^\perp}-1,
$$
where the plus superscript is the inverse on the complement and
zero on the kernel. These $T,T'$ are skew-Hermitian by normality
and the real-part identities. We have
$$
 T'=\tfrac12 RTR^*,\quad \|DT\|\le1,\quad
 c\|v\|^2\le\|Rv\|^2+28\|Dv\|^2\quad(v\perp W).                    \tag{B4}
$$
For the compression, solve $D'z=w$ in $(W')^\perp$.
Then $u=L^{-1}Q^*z$ has $Du=Q^*w/2$ and $z=w/2+Qu$.
Projecting the latter equation gives (B4), since
$Q^*w\perp W$ and $QQ^*=1$. Also $DT=1-D$ on $W^\perp$.
For the last inequality apply (B1) to $v+v_0$ with $v_0\in W$
chosen to minimize $\|Q(v+v_0)\|$.

Let $t_j,t'_j$ be the decreasing complex singular lists of $T,T'$.
Apply the last inequality of (B4) to $T$ and $TR^*$ and take
ordered eigenvalues of the squared forms. The nonzero singular
lists of $RT$ and $TR^*$ agree since $T^*=-T$. Including the
zero padding through $2(k-s)$ positions yields
$$
   4(t'_j)^2\le t_j^2,\qquad
   c^2 t_j^2\le4(t'_j)^2+28(1+c).                                  \tag{B5}
$$
Indeed the first inequality is contraction on both sides. For
the second use $c t_j^2\le s_j(RT)^2+28$ followed by
$c s_j(TR^*)^2\le4(t'_j)^2+28$. There is no gap assumption
on the retained spectrum. A positive singular value $\sigma$
of $D$ corresponds to $t^2=\sigma^{-2}-1$ in reverse order,
and the same holds on the primed side. Thus, now once per pair,
$$
 \sigma_j\le\sigma'_j\le33\sigma_j\quad(1\le j\le k),\qquad
 \sigma_{k+1}\ge 1/\sqrt{156}.                                     \tag{B6}
$$
The last inequality follows from (B1) on $\ker Q$ by min–max.
For $j>s$, (B5) gives the more precise upper bound
$$
 (\sigma'_j/\sigma_j)^2
 \le 4/c^2+[1+(28(1+c)-4)/c^2](\sigma'_j)^2
 \le 1+28(1+c)/c^2 < 33^2 .
$$
Equivalently,
$(\sigma'_j/\sigma_j)^2\le
(4/c^2)/(1-[1+(28(1+c)-4)/c^2]\sigma_j^2)$
when the denominator is positive. In particular
$\sigma'_j\le12\sigma_j$ for $\sigma_j\le1/128$.

## Reduced products and the integrated test

The kernel Gram enters **once**. Let $E$ be an isometry onto
$W$, $G=E^*Q^*QE$, $F=QE G^{-1/2}$. By (B1)
$5^{-s}\le\sqrt{\det_{\mathbb C}G}\le1$ and $F$ is an isometry
onto $W'$. Use the empty determinant convention. Then
$$
 H_s=2^{s-k}p_L H'_s/\sqrt{\det_{\mathbb C}G}.                         \tag{B7}
$$
For a proof with zero sea mass use a formal rank perturbation
$D_z=D+z\Pi$, $L_z=L+z\Pi$, $D'_z=2(1-QL_z^{-1}Q^*)$.
Sylvester's determinant identity gives
$\det D'_z=2^{2k}\det D_z/\det L_z$.
Since $LE=L^*E=Q^*QE$, one has
$F^*(\partial_z D'_z|_0)F=2G^{-1}$.
This is the same kernel slope as A/claude_donor_transfer/blocked_mass_law_and_index.md
T2.4, with a perturbation supported only on the kernel.
The two off-diagonal blocks of $D'_z$ relative to $W'$ are
$O(z)$ by normality at zero. Thus the kernel Schur complement
has leading term $2zG^{-1}$. Comparing the coefficients of
$z^{2s}$ gives
$$
 2^{2s}\det{}'D'/\det G=2^{2k}\det{}'D/\det L .
$$
The reduced determinants are $(H'_s)^2,H_s^2$ since nonreal
eigenvalues come in conjugate pairs and the only other nonzero
eigenvalue is one. Also $\det L=p_L^2$. This proves (B7).

For $s\le r\le k$ this gives the exact pointwise identity
$$
 H_r\,d\mu_B=
 H'_r\,d\mu'_B \frac{2^s}{\sqrt{\det G}}
               \prod_{j=s+1}^{r}\frac{\sigma'_j}{\sigma_j}.          \tag{B8}
$$
For $r<s$ both densities vanish. Thus for any measurable
restriction of the links and $h\le r\le k$,
$$
       2^h Z'_r \ \le\ Z_r\ \le\ 10^h 33^{r-h} Z'_r.                  \tag{B9}
$$
Indeed at fixed $s\le r$ the factors are between $2^s$ and
$10^s 33^{r-s}$. For the first quartet $r=h+2$ with $z_h>0$,
$$
    \frac{(2/10)^h}{33^2}\frac{Z'_h}{Z'_{h+2}}
    \ \le\ \mathbb E_{\nu_{h+2}}\sigma_{h+2}^2
    \ \le\ 5^h\frac{Z'_h}{Z'_{h+2}}.                                \tag{B10}
$$
The middle expression is $z_h/Z_{h+2}$ by (R7).
The primed ratio is itself the restored quartet expectation
under $H'_{h+2}d\mu'_B/Z'_{h+2}$ by the same spectral pairing.
Thus a cutoff-independent lower bound of order $(a\rho^2)^{h+2}$
is equivalent for these two explicit integrals.

There is also a comparison with no rank-dependent loss outside
the floor. Let $T_1\ge\cdots\ge T_K\ge0$, $T_1\le 1/128$.
Then
$$
 \begin{aligned}
  \prod_{j\le k}\max(\sigma'_j,T_j)\,d\mu'_B
   &\le \prod_{j\le K}\max(\sigma_j,T_j)\,d\mu_B\\
   &\le\prod_{j\le k}\max(\sigma'_j,12T_j)\,d\mu'_B .               \tag{B11}
 \end{aligned}
$$
Each product is a maximum over prefixes of
$H_m\prod_{j\le m}T_j$ in its own variables. Use (B8)
for the lower bound. For the upper bound take the last fine
index with $\sigma_m\le T_m$, using zero if none. This
maximizing prefix has $s\le m\le k$ by (B6), and the factor
in (B8) costs at most $10^s12^{m-s}\le12^m$.
For $I(x)$ of the rank note and its primed version $I'(x)$
with the same numerical floor $xj^{-5/2}$, this yields
$$
        10^{-h} I'(x)\ \le I(x)\ \le 2^{-h}I'(12x).
$$
At fixed $A>0$, $x=Aa\rho^2$ eventually satisfies the threshold.
With spacing written as $3a$ for the new matrix and the original
$\beta,\rho$ held fixed, the two primed budgets are $A/3$ and
$4A$. Hence boundedness for every fixed budget is equivalent at
this one step. Further iteration would require a fresh form
bound like (B1) for the actual next operator.

## Separating the protected integral

Use $\nu=\operatorname{Tr}[\Gamma(1-D)]$ for chirality $\Gamma$.
The adjusted collar index theorem A/nonabelian_center_index.md
and the even chiral multiplicities of A/spectral_mass.md give
$s\equiv\nu/2\equiv h\bmod 2$. Additional AP seams preserve the
index by continuous flat character interpolation on the signed
shifts, which leaves the plaquette bound and hence the Wilson
gap intact. The comparison of complex sign traces does not need
spin reality along this auxiliary interpolation. Every fermion
integral continues to use all four AP seams.

At $r=h+2$ only three strata can contribute to $Z_r$:
$$
  (s,|\nu|)=(h,2h),\quad (r,2h),\quad (r,2r).
$$
They correspond to the minimal kernel, an extra pair of opposite
chiralities, and a fully index-protected kernel, respectively.
The same partition works before and after the block. In particular
(B8) at $s=r$ costs only the Gram and dilation even on the
accidental stratum.

For a zero-mass way to isolate the protected part, use the actual
index density $q_x=\operatorname{tr}[\Gamma(1-D)]_{xx}$ and set
$$
 \Phi=\frac{\sum_{x,y}q_x q_y-4h^2}{4(r^2-h^2)}.
$$
This sum includes equal sites. Define the raw Berezin insertions
$$
 \begin{aligned}
 J_j &= \int d\lambda\, e^{\lambda^T C D\lambda/2}
                       \frac{(\lambda^T C\lambda/2)^j}{j!},\\
 J'_j &=3^{-k}p_L\int d\chi\, e^{3\chi^T C'D'\chi/4}
                       \frac{(3\chi^T C'\chi/4)^j}{j!}.
 \end{aligned}
$$
Their generating polynomials in a formal variable $z$ are
$\operatorname{Pf}(C(D+z1))$ and
$2^{-k}p_L\operatorname{Pf}(C'(D'+z1))$. These are auxiliary
bilinear coefficients in the indicated zero-mass laws. For $j<s$
both vanish. At $j=s$ they are $H_s$ and $2^{-k}p_L H'_s$.
Indeed the determinants factor by eigenvalues of even multiplicity,
the conjugate pairs have positive product and the Pfaffian sign is
fixed by the top coefficient $\operatorname{Pf} C=\operatorname{Pf} C'=1$
before the scalar prefactor. Thus
$$
 \begin{aligned}
 \int J_h\,d\mu_B&=z_h,&
 \int\Phi J_r\,d\mu_B&=Z_r(|\nu|=2r),\\
 \int J'_h\,d\mu_B&=Z'_h,&
 \int\Phi J'_r\,d\mu_B&=Z'_r(|\nu|=2r).                              \tag{B12}
 \end{aligned}
$$
For $s\le r$ the factor $\Phi$ vanishes at $|\nu|=2h$ and equals
one at $|\nu|=2r$. For $s>r$ the degree already kills the
contribution. This also works for the original mass coefficient
$c_r=[m^r]\operatorname{Pf}(C(D+m(1-D)))$ in place of $J_r$,
since only the leading coefficient at $s=r$ survives. The primed
insertion is an observable of the normalized kernel (B2). No
observable is defined by dividing by a fieldwise vacuum.

In particular a bound $x^r\int\Phi J_r\,d\mu_B\le C z_h$ is
necessary and by itself controls exactly the protected part. It
is equivalent up to constants to the primed bound by (B9).
The two other nonnegative strata need separate control to
obtain (B10)'s desired lower bound. These identities alone
supply no such uniform estimates, no separated-source or continuum
contact theorem and no comparison across inequivalent fluxes.
