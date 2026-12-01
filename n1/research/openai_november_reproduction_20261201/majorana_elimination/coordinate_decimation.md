# Exact Wilson elimination on the complement of a retained site lattice

Use the original four-dimensional Wilson operator $D$ with parameter one, bare mass $m$, adjoint compact links and the physical periodic-space, antiperiodic-time seam. Fix an odd integer $h\ge3$ dividing the torus side $N$. Keep all twelve gluino components at the sites with all four coordinates divisible by $h$. Let $E$ comprise the other sites. This is a partial integral in the original variables. Gauge links, fundamental Wilson weight and physical sources are retained. In particular this choice of retained Grassmann coordinates differs from the project's covariant averaged block.

**The eliminated block.** For a site spinor $u$ vanishing on the retained sites, write $v(x)=\|u(x)\|$. For the unitary adjoint transport including the fermion seam, $T_{xy}$, the triangle inequality on each nearest-neighbor bond gives
$$
 \operatorname{Re}\langle u,(D-m)u\rangle
 =\tfrac12\sum_{\langle x,y\rangle\;\mathrm{positive\ bonds}}\|u(x)-T_{xy}u(y)\|^2
 \ge\tfrac12\sum_{\langle x,y\rangle\;\mathrm{positive\ bonds}}|v(x)-v(y)|^2 .
$$
The scalar Dirichlet ground state is positive and simple. The complement of the holes is connected: retain one nonzero residue coordinate while changing the other coordinates, switching the protected coordinate as needed. Period-$h$ translations preserve the positive normalized eigenvector. Thus the sharp bottom of this scalar form, denoted $\lambda_h$, is the first eigenvalue of the $h^4$ periodic cell with its origin deleted.

The full scalar cell has Fourier eigenvalues $e(p)=\sum_{\mu\;\mathrm{axes}}(1-\cos(2\pi p_\mu/h))$, with $p$ taken modulo $h$. The origin has squared overlap $h^{-4}$ with each normalized Fourier mode. The principal minor determinant equals the full determinant times its origin-diagonal resolvent. Between zero and the least nonzero energy the resolvent is strictly increasing from negative to positive infinity, so its unique root satisfies
$$
 -\frac1{\lambda_h}
 +\sum_{\substack{p\ne0\\\mathrm{cell\ momenta}}}\frac1{e(p)-\lambda_h}=0 .
$$
At $h=3$, $e(p)=3j/2$ with $j$ the number of nonzero momentum coordinates and multiplicity $\binom4j2^j$. Clearing the denominators gives
$$
 4\lambda_3^4-44\lambda_3^3+147\lambda_3^2-147\lambda_3+6=0,
 \qquad \frac1{24}<\lambda_3<\frac1{23}.
$$
The resolvent sum including the zero mode is $-20483928/38022985$ at $1/24$ and $15252381/31988815$ at $1/23$. Consequently for every compact history and every $m\ge-1/24$ the block eliminating exactly $80N^4/81$ sites has a strictly positive singular-value lower bound $m+\lambda_3$, uniform in $N$. The constant $\lambda_3$ is sharp for the scalar comparison. This lower bound concerns the compressed Wilson block on those sites.

A rational certificate gives a convenient uniform inverse bound right at the endpoint. Assign weights $0,269,310,324,331$ to the five shells ordered by the number of nonzero coordinates modulo three. If $L$ denotes the scalar killed kinetic operator, the four nonzero shells give, in this order,
$$
 24(L-1/24)w=(7,2,12,5),\qquad
 \min_{1\le j\le4}\frac{[24(L-1/24)w]_j}{24w_j}=\frac1{3720}.
$$
For a symmetric nonnegative adjacency matrix $K$ and a positive comparison vector $w$, an entrywise inequality $Kw\le s w$ implies $\langle u,Ku\rangle\le s\|u\|^2$. To see this, write $u_i=w_i g_i$ and apply $2g_i g_j\le g_i^2+g_j^2$ against $K_{ij}w_iw_j$, then use symmetry. For the unnormalized adjacency here $L=4I-K/2$. The [Lean certificate](PointDecimation.lean) checks all 81 residue classes and proves the weighted inequality on an arbitrary finite set with the four shell multiplicities. The bondwise covariant comparison above then gives, including at $m=-1/24$,
$$
 \operatorname{Re}D_{EE}\ge(m+13/310)I,\qquad
 \|D_{EE}^{-1}\|\le3720\quad(m\ge-1/24).
$$

**Localization and sources.** Suppose $\delta=m+\lambda_h>0$. The four directional hopping operators on the full torus each have norm one: the forward and backward unitary shifts act on orthogonal spin projectors. Thus $\|D_{EE}\|\le8+|m|$. Set $\tau=\delta/(8+|m|)^2$, $q=(1-\delta^2/(8+|m|)^2)^{1/2}$ and $B=1-\tau D_{EE}$. Expanding $\|Bu\|^2$ gives $\|B\|\le q<1$. In the lattice graph distance $d(x,y)$,
$$
 \|(D_{EE}^{-1})_{xy}\|\le\tau\frac{q^{d(x,y)}}{1-q}.
$$
Indeed $D_{EE}^{-1}=\tau\sum_{n\ge0} B^n$ and terms of degree below the distance vanish. Write $R$ for the retained sites. The new Dirac quadratic kernel is $D_{RR}-D_{RE}D_{EE}^{-1}D_{ER}$. Coupling to any insertion before completing the square retains its shifted polynomial, including every contraction wholly in $E$. This follows by the [November shear and marginal with arbitrary insertion](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/QCD/Grass/Schur.lean), with the [oriented single-Majorana projection](partial_integration.md).

In the original charge orientation the conditional factor $\operatorname{Pf}(-(CD)_{EE})/\operatorname{Pf}(C_E)$ is positive: its square is $\det D_{EE}$, it is real by the Wilson charge symmetry and $\gamma_5$-Hermiticity, and continuation to arbitrarily large positive mass has no zero. The exponent $6|E|$ of its heavy-mass leading term is even. Its logarithm is the sum over $x\in E$ of
$$
 -6\log\tau-\tfrac12\sum_{n\ge1}\operatorname{tr}_{\rm spin,color}(B^n)_{xx}/n .
$$
Each term is real by $\gamma_5$-Hermiticity, gauge invariant by covariance, and uses only paths of length at most $n$. After degree $L$ the absolute sitewise tail is at most $6q^{L+1}/((L+1)(1-q))$. This explicitly accounts for the additional field-dependent factor in an ordinary doubled donor marginal. The retained Pfaffian can still have zeros and negative sign.

A sharper comparison for this logarithmic site density follows by cutting away the complement of the radius-$L$ ball about $x$. Call its intersection with $E$ the set $\Omega$. Put $\alpha=\log(1+\delta/8)$. Conjugation by an exponential of $\alpha$ times a 1-Lipschitz site distance changes a shift in each direction by at most $e^\alpha-1$; the opposite forward/backward spin projectors are orthogonal. The four directions cost together at most $\delta/2$. The resolvent of $D_{EE}+s$ between two site sets at distance $d$ therefore has norm at most $2e^{-\alpha d}/(s+\delta)$ for $s\ge0$. Principal restrictions and their direct sums obey the same estimate.

Compare with the direct sum of the restrictions to $\Omega$ and its complement. In the resolvent identity the cross-boundary hopping has norm at most four. One factor connects $x$ to the inner boundary at distance at least $L$, the other to the outside at distance at least $L+1$. Integrating the resolvent difference in $s$ gives the principal-log difference. Taking half the trace over the twelve spin-color entries gives
$$
 \left|\tfrac12\operatorname{tr}_{\rm spin,color}
 [(\log D_{EE})_{xx}-(\log D_{\Omega\Omega})_{xx}]\right|
 \le \frac{96}{\delta}e^{-\alpha(2L+1)} .
$$
This bound is independent of the torus size and of the area of the boundary. It estimates the gauge-dependent factor from eliminating a fixed set of fermions before the remaining gauge integral.

**The QCD-to-thermal seam change on the eliminated modes.** Let $F_{E,\sigma}$ be the positive eliminated Pfaffian factor at spatial spin seam $\sigma$, with the temporal seam antiperiodic, and let $F_{E,\rm th}$ use periodic space. Keep the same fundamental links and bare mass. Set $L=\lfloor(N-2)/2\rfloor$. A radius-$L$ site ball lifts to the lattice cover with all its internal edges: shortest representatives relative to its center differ along a candidate edge by less than $N-1$ in each coordinate, since $2L+1<N$. On this lifted ball any change of spin seam is conjugation by scalar site signs. Its intersection with $E$ inherits those signs. The cut-ball logarithmic trace densities are therefore identical. Applying the previous bound on the two sides gives, field by field,
$$
 \left|\log\frac{F_{E,\sigma}}{F_{E,\rm th}}\right|
 \le \frac{192|E|}{\delta}\,e^{-\alpha(2L+1)},\qquad
 |E|=80N^4/81\quad(h=3).
$$
This tends to zero uniformly over the compact gauge fields and $m\ge-1/24$, since $\delta\ge1/3720$. The full Pfaffian is the product of this positive factor and the retained oriented Pfaffian. The inequality remains meaningful when a retained factor vanishes. In particular, all sign dependence on the changed seam resides in the retained matrix; its magnitude and its signed gauge integral still require control.

For a sharper vacuum estimate, telescope the $k$ changed spatial axes one at a time. At each diagonal site $x$ move the differing sign in that axis to the bond opposite $x$ by a site-sign conjugation. This keeps the trace at $x$ fixed. In that circle let $f$ be distance from the coordinate of $x$. The distances of the seam bond endpoints sum to $N-1$ for both parities of $N$. Conjugation by $e^{\pm a f}$ changes only the hopping in this axis and costs at most $e^a-1$. For $0<a<\log(1+\delta)$, each weighted resolvent has norm at most $(s+\delta+1-e^a)^{-1}$. The two compressed operators differ only across this cut. Its forward and backward spin projections are orthogonal, so the difference between the operators, weighted on both sides by $e^{-a f}$, has norm at most $2e^{-a(N-1)}$. The diagonal resolvent identity, half spin-color trace, and integration in $s$ give
$$
 \left|\log\frac{F_{E,\sigma}}{F_{E,\rm th}}\right|
 \le \frac{12k|E| e^{-a(N-1)}}{1+\delta-e^a}.
$$
For $N\delta>1+\delta$, choose $e^a=(1+\delta)(1-1/N)$. The resulting bound is $12k|E|N(N/(N-1))^{N-1}(1+\delta)^{-N}$. This independent axial estimate was supplied by the OpenAI Codex scope reviewer. The earlier whole-Pfaffian comparison assumes a common spectral good event; here the eliminated-factor estimate holds on all compact fields. [Prior spin comparison](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/wilson_compact_ward_root/ward_review.md)

For $x,y\in E$ at distance $d\le L$, use the common lift in the same ball about $x$. In the resolvent identity the inner boundary is at distance at least $L$ from $x$, and the exterior at least $L+1-d$ from $y$. At $s=0$ this gives, after the corresponding endpoint signs are applied,
$$
 \left\|(D_{EE,\sigma}^{-1})_{xy}-(D_{EE,\rm th}^{-1})_{xy}\right\|
 \le \frac{32}{\delta^2}\, e^{-\alpha(2L+1-d)} .
$$
These are exactly the eliminated inverse contractions that occur when the November change of variables carries a source through a block. Propagation through retained modes is a separate term of the complete marked marginal. The finite clover responses in [the cluster comparison](cluster_seams.md) include both terms.

**Counting the remaining low modes.** Let $H=\gamma_5D$ be the Hermitian Wilson operator in the original charge and seam conventions. For real $t$ with $|t|<\delta$, $D_{EE}-t\gamma_5$ is accretive with lower bound $\delta-|t|$. Hence $H_{EE}-tI$ is invertible. On the positive chirality subspace the form of $H_{EE}$ is at least $\delta I$; on the negative chirality subspace it is at most $-\delta I$. This follows by writing $\langle u,H_{EE}u\rangle=\langle\gamma_5 u,D_{EE}u\rangle$ and taking real parts. Each subspace has dimension $6|E|$. Min–max gives exactly this many eigenvalues of each sign for $H_{EE}-tI$. Let
$$
 S(t)=H_{RR}-tI-H_{RE}(H_{EE}-tI)^{-1}H_{ER}.
$$
Block triangular Hermitian congruence equates the negative inertia of $H-tI$ to $6|E|$ plus that of $S(t)$, including when $S(t)$ has a kernel. For $-\delta<a<b<\delta$, writing $n_-(M)$ for the number of strictly negative eigenvalues of a Hermitian matrix, with multiplicity, gives
$$
 \#\{\text{eigenvalues of }H\text{ in }[a,b)\}
 =n_-(S(b))-n_-(S(a)),\qquad
 S'(t)=-I-H_{RE}(H_{EE}-tI)^{-2}H_{ER}\le-I .
$$
Thus the entire low spectrum can be counted on a matrix of dimension $12N^4/81$ at $h=3$. Since $H^2=D^\dagger D$, there are at most this many singular values of $D$ strictly below $\delta$. Computing one conditional count still leaves its distribution under the signed gauge integral to be determined.

There is a finite-range certificate for each count. Write $A=H_{EE}-tI$, $g=\delta-|t|$ and $M=8+|m|+|t|$. Then $0<g<M$, and the spectrum of $A^2$ lies in $[g^2,M^2]$. For integer $L\ge1$, let $T_L$ be the Chebyshev polynomial of the first kind and put
$$
 r_L(x)=\frac{T_L((M^2+g^2-2x)/(M^2-g^2))}
                 {T_L((M^2+g^2)/(M^2-g^2))}.
$$
Since $r_L(0)=1$, $(1-r_L(x))/x$ is a polynomial. Multiplying its value at $A^2$ by $A$ gives a polynomial in $A$ of degree at most $2L-1$. Its difference from $A^{-1}$ is $-A^{-1}r_L(A^2)$. On the indicated interval the numerator is at most one in modulus. The denominator is $(z^L+z^{-L})/2$ with $z=(M+g)/(M-g)$. Replacing $A^{-1}$ in $S(t)$ by this polynomial gives a Hermitian retained matrix of fine-lattice range at most $2L+1$. Its operator-norm error is bounded by
$$
 \varepsilon_L=\frac{32}{g}\left(\frac{M-g}{M+g}\right)^L ,
$$
because both off-diagonal hopping blocks have norm at most four. The counts of eigenvalues of this finite-range matrix strictly below $-\varepsilon_L$ and strictly below $+\varepsilon_L$ respectively bound $n_-(S(t))$ from below and above by min–max. The half-open endpoint convention applies also at a physical Pfaffian zero. Independent AI review of the inertia, endpoints and finite-range comparison: OpenAI Codex, transfer reviewer for this packet.

**Nested eliminations.** On odd cells the scalar comparison obeys
$$
 \frac1{3h^4}<\lambda_h\le\frac4{h^4-1}.
$$
For the upper bound use the trial function one off the hole and zero on it. For the lower bound, a nonzero momentum shell of largest centered coordinate $t$ has at most $(2t+1)^4-(2t-1)^4=64t^3+16t$ points and energy at least $8t^2/h^2$, using $\sin u\ge2u/\pi$ on $[0,\pi/2]$. With $M=(h-1)/2$ this gives
$$
 \sum_{\substack{p\ne0\\\mathrm{cell\ momenta}}}\frac1{e(p)}
 \le h^2(4M^2+6M)=h^2(h^2+h-2)\le\tfrac43h^4 .
$$
At $1/(3h^4)$ each nonzero-mode denominator retains at least half its original energy, so the resolvent sum is at most $-3h^4+8h^4/3<0$.

Take $h=3^j$ dividing $N$. The successive eliminations give the same marginal as the one-shot integral by finite Berezin Fubini with the inherited charge orientations. Each intermediate pivot is accretive with lower bound $m+\lambda_h$: for the new variables $x$, choose the old ones $y=-(D_{\rm old,old})^{-1}D_{\rm old,new}x$. The full quadratic pairing at $(y,x)$ equals the pairing of $x$ with that Schur pivot, and $\|(y,x)\|^2\ge\|x\|^2$. Earlier eliminated principal blocks inherit the same bound by compression. On the benchmark $m=-3/(25\log N)$, the explicit condition
$$
 18\,3^{4j}\le25\log N
 \quad\Longrightarrow\quad m+\lambda_{3^j}>1/(6\,3^{4j})
$$
admits a growing number of coordinate eliminations on divisible cutoffs. The estimate deteriorates with depth. B08 and C14 still require the signed Ward normalization, the physical critical mass and source bounds along the actual averaged multiscale map. The [prior two-level anchor calculation](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/averaged_gap/anchor_complement.md) uses a different joint fluctuation matrix.
