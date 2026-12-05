# Same spatial-bond Wilson chain: uniform literal Pfaffian orientation at heavy AND light real mass

The scope is the complete AP Wilson–Majorana operator on an isotropic lattice \(N^4\), even \(N=2n\ge36\), with periodic spatial periods and temporal AP period \(N\), with arbitrary fundamental SU(2) links on one fixed spatial bond at any set of distinct time levels. Every other adjoint link is identity (pure fundamental center lifts there are harmless for the Pfaffian). No restriction on angle, number of changed time levels, coupling, or real \(m\ge-1/2\). This is not an unrestricted gauge-field theorem.

## Compression and a uniform strict bound

Keep the actual active directed hopping difference with its complementary \(P^\pm_1\) projectors on the two endpoints. Finite-rank elimination gives \(p(U,m)/p(1,m)=\det(I+H_m B_U)^{1/2}\) with the continuous original Pfaffian orientation; \(\|B_U\|\le2\), with one local four-spin/three-color block per time. Here \(H_m\) is the free Green function between the actual compressed input and output. In spatial Fourier the endpoint maps are phased sums of the two complementary projectors (e.g. \(P_-+e^{ip_1}P_+\)), hence unitary. Temporal AP Fourier diagonalizes the full selected-bond Toeplitz map before restriction to the active clocks. Consequently \(\|H_m\|\) is bounded by the maximum over original AP temporal modes of the spatial average of the free inverse norm. Compression to a subset of times can only decrease this bound.

For \(h_i=1-\cos p_i\), \(H=h_1+h_2+h_3\), \(T=\sum_{i<j}h_i h_j\), the exact squared singular value of the dimensionless Wilson operator is
\[
 m^2+2(m+1)(H+h_0)+2(T+h_0 H).
\]
Drop \(h_0\) for nonzero spatial momentum, since \(m\ge-1/2\). Minimizing the remaining expression over this entire real mass interval gives \(2T+b(H)\) with
\[
b(H)=
\begin{cases}2H-H^2,&0\le H\le1/2,\\
1/4+H,& H\ge1/2.
\end{cases}
\]
Thus use the heavy comparator \(f_0=(1/4+H+2T)^{-1/2}\) and, as an upper bound for the possible small-momentum excess, add the entire inverse estimate \(1/\sqrt{(3/2)H}\) on the nonzero \(H\le1/2\) momenta. At zero momentum the actual AP contribution is at most \(1/(2N^2)\), since \(|\sin p_0|\ge\sin(\pi/N)\ge2/N\) for even \(N\).

The mean of \(f_0\) on every spatial periodic grid \(N\ge6\) is less than \(21/50\). For completeness, holding two coordinates fixed gives \(f_0=(A-B\cos p_i)^{-1/2}\), \(A>B>0\); writing \(A-B\cos p=C(1-r e^{ip})(1-r e^{-ip})\) with \(0<r<1\), its positive Fourier coefficients are proportional to
\(\sum_{j\ge0}b_{j+k}b_j r^{2j+k}\), \(b_j=\binom{2j}{j}/4^j\). They decrease with \(k\), so the \(N\)-grid average \(a_0+2\sum_{\ell\ge1}a_{\ell N}\) is decreasing with \(N\). Apply in each spatial coordinate separately. The exact \(6^3\) comparison has \(h=0,1/2,3/2,2\) with multiplicities \(1,2,2,1\), and its directed bound is less than \(21/50\).

For the low cube, \(H\le1/2\) forces \(|p_i|\le\pi/3\), then
\[
 h_i=2\sin^2(p_i/2)\ge\frac9{2\pi^2}p_i^2
       =\frac92(k_i/n)^2,\qquad p_i=\pi k_i/n.
\]
The sine inequality follows by monotonicity of \(\sin x/x\) up to \(\pi/6\). Group the nonzero momenta by \(j=\|k\|_\infty\le M=\lfloor n/3\rfloor\), at most \(24j^2+2\) points. The resulting low-cube average is no larger than
\[
 \frac{12M^2+14M}{12\sqrt3\,n^2}
 \le \frac{4/3+14/54}{12\sqrt3}.
\]
In particular
\[
 \|H_m\|\le \frac{21}{50}+
   \frac{4/3+14/54}{12(173/100)}+\frac{1}{2592}
   =\frac{5572693}{11210400}<\frac{249}{500}.
\]
Therefore \(\|H_m B_U\|<249/250\) on the actual entire compact support. The determinant cannot vanish, the skew Pfaffian is real, and the continuous original orientation gives strictly positive ratio on the connected open-free SU(2) domain, including every fundamental center lift. The free thermal operator never vanishes at real \(m\), so this propagates the same free reference orientation throughout the mass interval. In particular no sign or denominator assumption is required for this conditional chain.

## Uniform real mass response of the relative vacuum density

The identical compression bounds give \(\|H'_m\|\le \langle |D_0|^{-2}\rangle\) and \(\|H''_m\|\le2\langle |D_0|^{-3}\rangle\), with the maximum over AP temporal frequencies. For every nonzero spatial index \(j\), the global sine estimate \(h_i\ge2(k_i/n)^2\) and \(b(H)\ge H\) supply
\(\langle |D_0|^{-2}\rangle<2\) and \(\langle |D_0|^{-3}\rangle\le C(1+\log n)\), summing \((24j^2+2)j^{-2}\) or \(j^{-3}\) respectively. At the spatial origin the contributions are bounded by \(n^2/(2n)^3\) and \(n^3/(2n)^3\) using the true AP floor, not an artificial mass. These are volume-uniform derivative bounds except the indicated harmless logarithm at second order.

Write the link quaternions \((q_{0,t},v_t)\), \(Q=\sum_t |v_t|^2\). The two complementary spin parts of \(B_U\) use \(R_t-I\) and \(R_t^T-I\), with \(\|B_U\|_{\mathrm{HS}}^2\le32Q\) and color-scalar circle diagonals of \(H_m,H'_m,H''_m\). The linear trace in each \(\mathrm{Tr}(H_m^{(j)} B_U)\) is bounded by \(C_j Q\) using the exact SU(2) identity \(\operatorname{tr}(R_t-I)=-4|v_t|^2\), not by \(\sum |v_t|\). Every remaining term in the absolutely operator-convergent logarithm uses at least two \(B_U\)'s, with two Hilbert–Schmidt factors. The same cancellation applies after differentiation, e.g. \(\mathrm{Tr}((I+H_mB_U)^{-1} H'_mB_U)=\mathrm{Tr}(H'_mB_U)-\mathrm{Tr}((I+H_mB_U)^{-1}H_mB_U H'_mB_U)\). Thus
\[
|\log(p(U,m)/p(1,m))|+
 |\partial_m\log(p(U,m)/p(1,m))|\le C Q,\qquad
 |\partial_m^2\log(p(U,m)/p(1,m))|
 \le C(1+\log N)Q .
\]
The formulas refer to the genuine relative full Pfaffian, not to Gaussian moments normalized by a surrogate signed measure. They allow direct conditional-compared heavy/light mass transport on this family but neither certify the unrestricted Ward sign nor earn an ambient mass-tuning or C07 point.

## Actual many spatial-bond chains separated at the massive spatial scale

This addendum is independent of an angular/radius cutoff, but uses a real
bare mass separated from zero: let \(\mu\in(0,1/2]\) and
\(m\ge-1/2,\ |m|\ge\mu\). Now allow arbitrary SU(2) values along any
subset of time levels on each of any set of spatial bonds on the same
lattice. Bond origins have periodic max-distance at least \(R\),
\(R\le N/4\), and all other adjoint links are identity. Bond directions
may be chosen independently; each selected endpoint spin map has the
same complementary-projector property in its own direction. Put
\(t=\mu/24\). A sufficient separation is
\[
 R\ \ge\ t^{-1}\log(10^{10}\mu^{-1}).
\]
At the prescribed logarithmic bare mass \(|m|\asymp1/\log N\), this
is \(O(\log N\log\log N)\): the controlled families can contain a
growing array, not just one bond.

Proof: by the exact free Wilson symbol, \(\|D_0(m)^{-1}\|\le\mu^{-1}\)
for all real \(m\) in this range. Apply scalar spatial weight
\(e^{t\,d_{\rm sp}(\cdot,X)}\) (periodic distance), independent of time,
to the free operator. Commutation changes at most six nearest spatial
hops with norms at most one and changes no temporal hop, so the
operator difference is at most \(6(e^t-1)\le12t\le\mu/2\).
The resolvent Neumann estimate gives kernel compression between two
spatial endpoint sets with bound \(2\mu^{-1}e^{-t d_{\rm sp}(X,Y)}\)
in the full AP time-space-spin-color norm. In particular the off-diagonal
bond block of \(H\) has this bound, also when only a subset of times
is active. Its diagonal bond blocks each obey the single-bond
\(\|H_{aa}\|<.498\), independently of direction.

A periodic packing bound gives at most \(10^4(j+1)^3\) origins in
the max-distance shell \([jR,(j+1)R)\) about an origin. Indeed one
may pack disjoint max-balls of integer radius \(\lfloor R/3\rfloor\)
and enclose them in the max-ball of radius \((j+1)R+\lfloor R/3\rfloor\);
the torus minimum-volume correction only reduces the enclosure bound.
Endpoint distance is at least \(jR-1\). Therefore for \(tR\ge\log2\)
both row and column sums of off-diagonal block norms are at most
\[
 2\mu^{-1} e^t\,10^4\, e^{-tR}
       \sum_{j\ge1}(j+1)^3 2^{-(j-1)}
 < 4\cdot10^6\,\mu^{-1} e^{-tR}.
\]
(The displayed scalar sum is 102.) With the stipulated separation this
is less than \(1/2000\). Block Schur gives \(\|H\|<.4985\), so
\(\|HB_U\|<.997\) for all compact gauge fields in this array, and the
real Pfaffian again retains its original positive orientation. The
same linear color trace plus Hilbert–Schmidt proof yields
\(|\log(p/p_0)|\le C\sum_{a,t}|v_{a,t}|^2\) with \(C\) volume
independent. This is a genuine full-support compact array and preserves
all fundamental center lifts and the complete physical Wilson action
restricted to it; it does not replace the unrestricted Haar exterior
or prove any massless trajectory. At \(m=0\) the off-diagonal massive
separation argument is not available; only the one-bond theorem
above claims the full interval including zero.
