# A large weak trace with no two-line witness

Use the law, notation and inputs of [README](README.md), including
the fixed sign, all four AP cuts and the original trajectory.
Assume the smooth and geometric inputs in PI/diffuse (F3) and
PI/geometry, and the pressure inputs in low_rank_pressure, called
R/pressure here. These hypotheses are made at the same physical
side. We construct a rare event on which the **pointwise** last
proposed sufficient implication in [probes](probes.md) fails,
even when restricted to roots of positive majority weight.
There is no lower bound of order one on its integrated contribution.

## Statement

Write $V=N^4$, $R=\lfloor\beta\rfloor$, $K=N^3$,
$L=\lfloor\beta^{4/3}\rfloor$, $\ell=1+\log\beta$ and
$M=V\beta^{-3-1/100000}$. Use either the full signed protected
event or the fixed PI removals on masks with
$$
 m'=o(\beta),\qquad H=O(\beta/\ell),\qquad \eta=o(1).
$$
Here $H$ counts exposed three-faces as in PI/boundary (F6)
and $\eta$ is the regional energy tolerance. This includes the
connected masks through $10\log N/\log\log N$ and full cubical
Dirichlet boxes of $o(\beta)$ links, simultaneously, in both
minimal signs. The bound on $H$ can be dropped for
$\eta=O(\sqrt{\ell/\beta})$. For other $o(\beta)$ masks with
$\eta=o(1)$ see §6.

There are predetermined centers $z_i$, $1\le i\le K$, and a
measurable field event $\mathcal T$ such that at the first node
$$
 e^{-o(M)}
 \le E_m\left[\mathbf1_{\mathcal T}\sum_{i\ \mathrm{good}}
                                    \tau_Y(z_i)\right]
 \le \Pr_m(Y\in\mathcal T)
 \le \exp(-c K L^4\log N).                                      \tag{A1}
$$
The two bounds have very different speeds. On $\mathcal T$
the full kernel has complex dimension $2r$ and at least $K/3$
centers are good. At **each** good center, uniformly through
$0\le x\le1/2$,
$$
 \begin{split}
 &\tau_Y(z_i)\ge e^{-o(M)},\qquad
 \tfrac12\operatorname{Tr} C_R(S_x-J_{z_i x})\ge c\beta^3,\\
 &\operatorname{Tr}G_{z_i}\le N^{-2},\qquad
 \sup_{\|v\|_2\le1}\|B_{z_i x}(u)\|/U_{z_i}\le N^{-1}.             \tag{A2}
 \end{split}
$$
The last line holds even for unit link weights, in the notation
of KC/probes and (W1), and with any additional contraction
weights. All these links have fixed positive angular slack.
$C_R$ is the spatial cut to $B_R(z_i)$ on the minority domain.
In particular the score is large even after **both** the first
and second positive tests, since the second multiplier has norm
at most $N^{1/25-2}$. No choice of a direction recovers the
required pair of lines. The upper bound in (A1) is only for
the selected event, whose cost in the actual local mean tends
to zero by the $3|B_R|$ cap. Neither the event nor its lower
bound requires a typical kernel weight or the high-$L_0$ test
of KC/README.

## 1. Place the patches and count local opposite modes

Use the double-wrap representative. Start with the fixed
protected smooth seed $Q$ of PI/diffuse (F3). There are
at least $cV$ nonwrap sites with
$\operatorname{tr}P_Q(z,z)\ge c/V$ for $P_Q$ the kernel
projection of $D(Q)$. Indeed for a unit zero mode $v$,
$\|(L_Q+N^{-2})^{1/2}v\|\le C/N$ for the signed covariant
Laplacian by F/anchors. The heat bound there gives
$\|\mathbf1_E v\|\le C|E|^{1/4}/N$ for every set of sites $E$.
To see this, split the inverse square root of $L_Q+N^{-2}$ at
eigenvalue $|E|^{-1/2}$. The high part has the required norm.
On the low part sum dyadic shells using the diagonal spectral
bound $C u^2$ through height $u$ by the heat estimate at time
$1/u$. The squared Hilbert–Schmidt norm after restriction is
at most $C |E|^{1/2}$. The sites with $|v(z)|^2\ge1/(2V)$
carry at least half the mass. Discard strips of width $10L$
along the seams and greedily select $K$ centers at mutual
coordinate sup distance $>10L$, possible since $K L^4=o(V)$.
Use AP cuts at the wraps.

Choose $n$ the first $32\cdot3^j\ge\beta^{1/4}$, so $n\mid N$
eventually. Inside each coordinate cube of radius $L$ about
$z_i$ the target links are diagonal, with Lie potentials
$$
 A_2=-i\sigma_3\pi(w_1-z_{i,1})/n^2,\qquad
 A_4=-i\sigma_3\pi d(w_3-z_{i,3})/n^2,\qquad A_1=A_3=0 .
$$
Here $d=\pm1$ is chosen for zero modes of chirality **opposite**
the protected sign. Multiply the potentials by a scalar taper
one on that cube and zero beyond radius $2L$ with Lipschitz
constant $C/L$. No two supports meet. On links with tails
within $2L$ use the path
$$
             Q_e\exp(-s\log Q_e)\exp(s A_e),\qquad 0\le s\le1,    \tag{A3}
$$
and keep $Q_e$ elsewhere. The abrupt untwisting of the anchor
at the outer boundary costs $O(1/N)$ per changed link there.
Since the $A_e$ commute and their first differences cost
$C/n^2$, all corrected face chords are $O(\beta^{-1/2})$.
This path preserves the actual index by the Wilson gap. The
outer shell compensates the internal field. We do not change
the binary periods.

For an auxiliary spectral calculation repeat the $n$-cell
Cartan links of F/anchors lines 133–149 with integral entries
$M_{12}=1,M_{34}=d$, zero others and no added phase, over
the entire $N$ torus. Its **represented** charged face phases
agree with the target in the inner cubes. They are related by
diagonal site rotations there, since the ratio has trivial
elementary curls on a contractible grid. Extend rotations
arbitrarily outside a cube when comparing operators. Signs on
its internal links from the fundamental lift are irrelevant.
This calculation inserts no auxiliary flux law into the target.

On the charged colors the Hermitian operator $\Gamma D$ of
this reference has precisely $2(N/n)^4$ complex zero modes of
the chosen chirality and a gap $c/n$ on their orthogonal
complement. In detail, translations by $n$ with the four spin
cuts give $(N/n)^4$ cell characters. Each charged line sees
the cell with its own flat boundary phases. Spread those phases
evenly on edges relative to AP. For a single charged line this
is exactly its restriction in the two-line divided-charge
construction of F/anchors with arbitrary constant $\alpha$.
The conjugate line in that construction takes the reciprocal
flat twist, which need not equal the other line of that same
character. For each fixed $\alpha$, the two nonzero skew
blocks give one continuum zero per charged line in the same
chirality by F/anchors lines 157–183. The smooth index and
compactness proof there gives precisely those two lattice
zeros and the $c/n$ gap, with neutral AP color gapped.
Charge conjugation exchanges the two charged lines. The index
remains constant through phase changes. Uniformity follows by
taking a convergent subsequence of phases if a gap fails.
In a common phase chart the operator changes by at most
$C|\Delta\alpha|/n$ by the Wilson resolvents, contradicting
the fixed-limit gap. Reflecting one axis interchanges the
chiralities. We only use the charged spectral projection $P$,
extended by zero on neutral color.

Every cell therefore contributes trace two to $P$ by cell
translation invariance, so
$$
 \operatorname{Tr} C_R P\ge c R^4/n^4\ge c'\beta^3 .                \tag{A4}
$$
Here and below the reference is in the matching local frame.
For the leakage bound use the charged Hermitian resolvent on
the circle of radius $c/(2n)$ about zero. Conjugation by
$\exp(\gamma\,\mathrm{dist}(\cdot,B_R)/n)$ changes the
Hermitian operator by at most $C\gamma/n$ by the exponential
site bounds of A/marked_locality and row and column sums.
For a sufficiently small fixed $\gamma$ the conjugated
resolvent costs $O(n)$ so its contour projection has bounded
norm. Consequently $\|\mathbf1_{B_{L/2}^c}P C_R\|\le C e^{-c L/n}$
using graph balls. No neutral spectral gap was needed.

Suppose now that a true field agrees in those inner cubes
up to represented link errors $O(N^{-9})$ in suitable frames.
Then $\|D(Y)P C_R\|\le C N^{-9}$. Indeed a sum of sign
polynomials through range $L/4$ compares inputs supported
in $B_{L/2}$ using only the inner links. In the degree-$j$
power of $1-H_W^2/256$ the difference is bounded by
$Cj q^{j-1}N^{-9}$ with fixed $q<1$ by telescoping and the
two real gaps. The series tails are exponentially small and
$L/n\asymp\beta^{13/12}\gg\log N$. Hence
$\|(1-S_x)P C_R\|\le C N^{-9}/t$ on the stated half sweep.
Taking the trace of $C_R(S_x+1-S_x)P C_R$ gives
$$
 p\le\sqrt{p\,\operatorname{Tr} C_R S_x}
              + C |B_R| N^{-9}/t,\qquad p=\operatorname{Tr}C_R P
$$
by Hilbert–Schmidt Cauchy. Thus
$\operatorname{Tr} C_R S_x\ge c\beta^3$ without interchanging
the cuts. This is a count in the true opposite Weyl spectrum,
not an assumed persistence of the reference zeros.

## 2. Detect majority weight at a marked point

Write $m_0=2r$, $H(Y)=\Gamma D(Y)$, $E_i$ for the
site projection at $z_i$ and use the same fixed $P_Q$ as above.
The function
$$
 h_i(Y)=[v^{m_0}]\left\{\det[H(Y)+v(P_Q+E_i)]-
                              \det[H(Y)+v P_Q]\right\}            \tag{A5}
$$
is holomorphic in complexified links on the sign chart.
There is no deformed adjoint or moving kernel in this formula.
It vanishes at larger nullity. At nullity $m_0$ take a complex
isometric kernel frame $Z$. The coefficient is
$$
 \det{}'H(Y)\,
       [\det(Z^*(P_Q+E_i)Z)-\det(Z^*P_Q Z)]
$$
by expanding at the kernel columns in a unitary eigenbasis.
The bracket is nonnegative and at most
$C\operatorname{Tr}(Z^*E_iZ)=C m_0\tau_Y(z_i)$ by integrating
the determinant derivative along the positive segment. The
adjugate is bounded there since the dimension is fixed and
the norm is at most two, also at singular matrices. At $Q$
the bracket is at least $\operatorname{Tr}(P_Q E_i)\ge c/V$,
by the positive product expansion about identity. Thus
$$
 |h_i(Q)|\ge(c/V)|\det{}'H(Q)|,\qquad
 |h_i(Y)|\le C\tau_Y(z_i) H_r(Y)^2,                               \tag{A6}
$$
where $H_r$ is the product after the first $r$ skew slots,
zero at extra zeros. The two powers in (A6) are complex
determinant multiplicities. The experiment still uses a
single clipped Pfaffian. We estimate (A5) in chosen frames
and use only its consequences for invariant observables.

**A common endpoint.** Let $Y(s)$ denote (A3). In a complex
tube of radius $8\delta$ about $[0,1]$, with
$\delta=c n^2/L$, its links differ by a sufficiently small
constant from real path links. Use A/marked_locality §§1–2
with inverse backward hops. The complex sign is holomorphic
and bounded there. In particular for each $i$,
$$
 \sup\log |h_i(Y(s))/\det{}'H(Q)|
                    \le C K L^4\log N\le N^{3+o(1)} .             \tag{A7}
$$
Compare each determinant on $|v|=1$ with the invertible matrix
$H(Q)+P_Q$, of inverse norm at most $CN$ by (F3). Their
difference, before multiplying by this inverse, has rank
$O(K L^4)$ up to norm error $O(N^{-40})$. Indeed use the
sign truncation of range $C\log N$ as in KC/coarse (N4).
Every noncancelling path meets a changed link and the added
projections have bounded rank. After multiplying by the
inverse, all but $O(K L^4)$ singular values are at most
$1+O(N^{-39})$, the rest at most $CN$. Apply Cauchy in $v$.

Transfer the log lower estimate of (A6) along the tube.
Normalize the analytic function in (A7) to modulus at most
one by dividing by the exponential of the displayed upper
bound. Along a chain of centers from zero to one with steps
at most $\delta$, let the loss be minus the log of its
supremum on the closed disk of radius $\delta$. At the next
center the loss at radius $2\delta$ is at most the old loss.
Hadamard three circles at $\delta,2\delta,4\delta$ gives at
most twice that loss at the new inner disk. The multiplier
is $\exp[O(\beta^{5/6})]=N^{o(1)}$, hence the loss stays
$N^{3+o(1)}$ or smaller.

Use a point attaining the last supremum as center. Jensen
at radius $6\delta$ counts at most $N^{3+o(1)}$ zeros through
$4\delta$. Remove the zeros inside a circle of radius between
$3\delta$ and $4\delta$ missing zeros on its boundary, by
disk Blaschke factors. The remaining negative log modulus is
nonnegative harmonic and bounded by a fixed multiple of the
center loss within $2\delta$ by Harnack. Each removed factor
costs $O(\log N)$ in average negative log on the real interval
$[1-N^{-12},1]$ by integrating the logarithm of the distance
to the projected zero. The normalized loss has mean at most
$N^{3+o(1)}$ there. By averaging over $i$ as well, choose a
single real $s$ there such that at least $3K/4$ centers satisfy
$$
 |h_i(Q')|\ge e^{-N^{7/2}}|\det{}'H(Q)|,\qquad Q'=Y(s).           \tag{A8}
$$
In particular $Q'$ has exact nullity $m_0$ and its inner links
are within $O(N^{-12}L/n^2)$ of target. Taking an arbitrary
endpoint at $s=1$ instead could lose this nonvanishing test.

## 3. Preserve the fixed exclusions

Use the tube modulo site rotations of radius
$C_0\varepsilon$, $\varepsilon=\sqrt{\ell/\beta}$, around $Q'$,
for fixed $C_0$ large enough for §4. On the links with tails in
the cubes of radius $2L+10$ impose the stronger radius $N^{-9}$
in the same frame. The following also holds if the patch radius
in **link chord** is relaxed to $C_1/\sqrt\beta$ for any fixed
$C_1$. All fields there have positive corrected density and
index $2\chi r$ by short link paths.

The argument of PI/boundary (F6) works with the following
changes. The starting cubical charge on the region incident
to $m'$ links now costs $C m'/\beta$ by the $O(\beta^{-1/2})$
face cap and PI/geometry (G1). On each exposed three-face
containing a link changed by (A3), all its link speeds along
the vertical geodesics are $O(\beta^{-1/2})$ by the fixed
width halo. Thus vertical curvature costs $O(\beta^{-1/2})$
and tangential curvature $O(a_D+\beta^{-1/2})$ by the same
facewise extension and interpolation as (F6). Here $a_D$ is
the proposed filling's maximum face chord there. On every
other exposed face $Q'$ is exactly $Q$ there, so the original
bounds $C\varepsilon$ and $C(a_D+N^{-2}+\varepsilon^2)$
apply. Summing the products on the sides and using
$\sum_D a_D^2\le32\eta$ gives for a putative minimal repair
$$
 1\le|\nu_U-\nu_{\rm repair}|/4
 \le C(\eta + m'/\beta+\varepsilon\sqrt{H\eta}+
                           H\varepsilon^3+H/\beta).               \tag{A9}
$$
The right side tends to zero for either stated family since
$H\le64m'$. This even works when $H\ell\eta/\beta=o(1)$.
There is no determinant test on a proposed repair in this
exclusion.

## 4. Integrate the site detector in the original law

Use R/pressure (P1)–(P9) at zero mass, with its path-frame
and folded inputs. Write $R_0\asymp\beta/\ell^2$ for its frame
length, $u=1/(8R_0)$, $b_*$ for its larger comparison floor,
$\mathcal M_0$ for the auxiliary integral and $C_0(v;Y)$
for the **undivided** single-Majorana clip at height $v$.
The constant for the tube in §3 is unrelated to this notation.

Use the framed input on the good event (P3). Retain the
thermal path $T(z)$ and shifted invertible denominator $L_*(z)$
of (P5)–(P6), including all original framed links. In the
target path start at $Q'$. Let $E'$ contain all links with
tails inside the cubes of radius $2L+10$, together with all
wraps. On the complement the anchor is exactly $Q$ and the
formula in (P5) is unchanged. Redraw the wraps by the stated
independent Lie balls of radius $\beta^{-1/2}$, and the other
links of $E'$ by independent Lie balls of radius $N^{-12}$.
Each redrawn link follows $Q'_e\exp(z Y_e)$ with its own
redraw. For the Hermitian-on-real matrix $H_z$ of this four-AP
path, the analogous trace estimate is
$$
 \|H_z-T(z)\|_1\le C S',\qquad S'=N^3+K L^4,\qquad |z|\le4 .
$$
Indeed only the $O(S')$ exceptional hops and seams can differ
by order one. The remaining link differences are $O(N^{-1})$.
Both paths stay in their own complex sign charts by the
$O(\varepsilon)$ movement from their real anchors. Apply
the resolvent identity as in (P5). Put
$D_*=1+R_0 S'+V/R_0^4$, so $\ell D_*=o(M)$.

In the chosen path frames take the quotient
$$
              f_i(z)=u^{m_0}h_i(Y(z))/\det L_*(z),
$$
where here $Y(z)$ denotes the new target path. Its log modulus
is at most $C D_*$ on the disk. For this apply Cauchy on
$|v|=u$ in (A5) and the determinant trace-norm bound against
$L_*(z)$ with inverse norm $O(R_0)$. The two numerator lifts
have trace norm $O(u)$ and the denominator shift has trace
norm $O(V/R_0^5)$. At zero the log modulus is at least
$-C D_*-N^{7/2}$ for each center of (A8). Indeed compare
$\log(u^{m_0}|\det{}'H(Q)|)$ to $\log|\det L_*(0)|$
**at the original smooth seed**, exactly as in PI/diffuse §2
or (P6). The nonzero-slot loss is at most
$\int_0^u CVv^4\,dv/v$ there. The small-mode count at $Q'$
is neither assumed nor used in this comparison.

On $I=[1-\beta^{-6},1]$ the mean negative log after normalizing
the upper bound costs $C\ell(D_*+N^{7/2})=o(M)$, by the
Jensen and Harnack argument of (P8) or the disk calculation in
§2. Average over the centers of (A8) and use Markov twice.
For at least half of this interval at each fixed input and
redraw, at least $K/2$ centers satisfy, with a common
deterministic $d_N=o(M)$,
$$
 C\tau_Y(z_i) u^{2r} H_r(Y)^2
 \ \ge\ u^{m_0}|h_i(Y)|\ \ge\
                \exp(-d_N) C_0(u;Y)^2 .                           \tag{A10}
$$
The last step compares $\log|\det L_*(z)|$ to the complex
floored log of $H_z$ by the same trace bound, since the
denominator singular values exceed $u$. Undoing the input
frame after taking (A6) leaves the two outer quantities
invariant. Since $u^r H_r\le C_0(u)$ and $\tau\le1$, (A10)
implies both a positive origin weight and a hard product
estimate. In particular no accidental zero remains on this
selected event. The ambient measure still retains them.

Define $\mathcal T$ by the narrower tube of §3 and the outer
inequality in (A10) for at least $K/2$ centers, allowing
the same constants. These are measurable conditions by
compact frame choices and spectral calculus. Take $g=
\mathbf1_\mathcal T C_0(t)$ in (P9). Here $C_0(t)\ge t^r H_r$
and $t<u$ eventually. On the good fraction the factor
$(t/u)^r$ costs $O(\log N)$ in negative log. By (P4) and the
comparison after (P9) with $S'$ in place of $S$, these good
values of $g$ are at least the original auxiliary density
$e^{F_0}$ times $\exp[-o(M)]$. To check the pushforward,
first move only nonredrawn links as in (P9), leaving every
other input link fixed. The maximum-chord and differential
estimates restrict to this same coordinate subset. The
displacement has Lipschitz cost $C R_0\beta^{-6}$ including
the unchanged coordinates as inputs. This gives injectivity
and log Jacobian cost $O(V R_0\beta^{-6})$. After this change,
recover the original frame and bound the conditional Haar
densities of all redraws by $\exp(C S'\log N)$. The gauge
weight comparison costs $O(V\beta^{-5}+\beta S')$ in log by
the corrected collar and the number of incident faces.
Integrate out the old exceptional links. All these costs are
$o(M)$, as is $R_0(S'+V\beta^{-6})$ for the last clip comparison.
Hence by (P3) and the upper side of (P1)
$$
 \int_\mathcal T C_0(t)\,d\mu_B\ge e^{-o(M)}\mathcal M_0,\qquad
 \int_\mathcal A C_0(t)\,d\mu_B\le e^{o(M)}\mathcal M_0 .           \tag{A11}
$$
The intermediate thermal fields are only a change of integration
variables for a lower bound. Both displayed integrals are in
the actual sector with its original gauge weight. The same
forced power cancels between them.

## 5. A simultaneous failure of the two tests and the upper estimate

On $\mathcal T$ let $K_i$ be the exponential multiplier $K_{z_i}$
of (W1). Since the balls are disjoint and separated by a
multiple of $L$, $\sum_i K_i^2\le C I$. For example outside
distance $2R$ of each center bound its summand by an exponential
in the distance to that center, then sum over all sites.
In complex Hilbert–Schmidt norm
$$
 \sum_i\|P_0^+ K_i\|_{HS}^2\le C m_0 .
$$
Hence all but $O(N^{5/2})$ centers have
$\|P_0^+ K_i\|_{HS}\le N^{-5/4}$. Call the intersection with
the centers passing the outer inequality in (A10) good.
It has size at least $K/3$ eventually. For each such center,
$\operatorname{Tr}G_{z_i}\le C R^4 N^{-5/2}$ by the single
link localization in (W10), inserting $P_0^+ K_i$ on the
output before taking Hilbert–Schmidt norms. Thus
$\operatorname{Tr}J_{z_i x}\le N^{1/5-2}$ eventually.
Combine with (A4) and its transfer. For (W1), the quadratic
coefficient has the same outside factor $P_0^+ K_i$, with
at most one internal inverse costing $U_{z_i}$ as in (W10).
Even with (W12), the leftmost link has
$\|P_0^+K_e\|\le\|P_0^+K_i\|_{HS}$ and the remaining factors
cost at most $C(1+R)^8 U_{z_i}(u)$ by the link expansion,
summing all ordered pairs. This proves (A2) simultaneously.
In particular there is no choice of a preferred direction or
kernel basis in the estimates. By (A11), (A10) and KC (L16)
we obtain the lower side of (A1), absorbing constants and
sums in the indicated logarithmic cost.

For the upper side, take $j\asymp K L^4$ positive links of
direction one with fixed transverse parities in the cubes
of radius $L/2$. No two share a plaquette. For each, the
trace of its corrected $12$ plaquette on $\mathcal T$ lies
within $O(N^{-9})$ of the value at $Q'$, a gauge-invariant
condition. At fixed exterior their joint Haar volume is at
most $(C N^{-9})^j$, since each trace depends on just one
selected link with bounded trace density on $SU(2)$.

For clarity, one must account for the determinant and
restrictions in using this volume. Start at any such selected
field in $\mathcal T$. The proof of KC/coarse (N3)–(N6)
applies with $3j$ variables and real half side $b/(4\sqrt\beta)$.
The starting incident chords are $O(\beta^{-1/2})$, sufficient
for the uniform lower bound on the bump and continued sign.
The changed paths of range $C\log N$ meet at most
$O(K(L+\log N)^4)=O(j)$ sites. Thus the same hard minor
times Wilson exponential has complex log upper bound
$C j\beta$ and is one at zero. The entire real cube stays
in the **retained** index event by the relaxed tube in §3.
Consequently the full conditional integral dominates the
starting density times $(c\beta^{-3/2})^{3j}$ by (N6).
Use this at every starting point and integrate the trace
windows. The conditional probability is at most
$(C N^{-9}\beta^{9/2})^j$, uniformly where defined.
Integrate and apply KC (L16). This proves the upper side
without assuming that the bin table is independent of the
patches.

## 6. Fallback for all $o(\beta)$ masks

For arbitrary extra PI masks of size $o(\beta)$ with
$\eta=o(1)$, without the boundary hypothesis, a variant
of (A1) has lower bound $e^{-CV}$ and upper bound $e^{-cV}$,
with $e^{-CV}$ in (A2). This variant also avoids R/pressure's
fine error estimate, using SD/coarse (K5) and KC (L16).
Use the same $Q'$ in §2 and fix a spanning tree to its link
values. Vary the other $3V+1$ links by right Lie balls of
radius $c_0/\sqrt\beta$, reduced to $N^{-12}$ on the patch
cubes of radius $2L+10$. All affected face chords are
$O(\beta^{-1/2})$ throughout. Every $o(\beta)$ mask has
regional energy $o(1)$, so PI/geometry (G2) excludes every
stated repair.

On each ray of simultaneous dilation by $w$ in this product,
(A5) has log upper bound $CV$ on $|w|\le4$ by Cauchy and
bounded signs. At zero it has log lower bound $-CV$ on
the centers in (A8), since integration of the (F3) count
gives $\log|\det{}'H(Q)|\ge-CV$. Repeat the averaging of §4
on $1/2\le w\le1$ without a denominator. For at least half
the interval at least $K/2$ centers have
$\tau_Y(z_i)H_r(Y)^2\ge e^{-CV}$. At fixed $w$ the dilation
pushforward of the uniform ball law is bounded by $e^{CV}$
times that law by the Haar chart Jacobians. Hence the
subevent defined by these last invariant inequalities on the
gauge saturation of the product has at least $e^{-CV}$ times
its original tree-fixed product volume. As in KC/local (L15),
that volume is
$\beta^{-9V/2} c_0^{9V}\exp[O(V)+o(V)]$ for fixed $c_0$,
with constants in $O(V)$ independent of small $c_0$.
The patch reductions cost $O(K L^4\log N)=o(V)$.
For the upper volume bound after gauge saturation cover the
remaining root rotations by an $N^{-12}$ net of polynomial
size and enlarge all radii by a constant.

The gauge product after cancelling $e^{6\beta V}$ and the
undivided clip are each between $e^{-CV}$ and one on the
selected subevent by the face caps and (A6)'s product test.
Use (K5)'s $\beta^{-9V/2}\exp[O(V)]$ normalization and choose
$c_0$ sufficiently small in the upper bound. The response
argument of §5 and KC (L16) complete this variant. Its event
need not be the same as that of (A1).

In both variants a pointwise trigger requires a further
restriction, for example quantitative majority mass in the
ball. The construction does not decide the resulting joint
tail, the overall mean of the weak score or any continuum
lower rate for physical source rows.
