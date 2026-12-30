# An exterior charge test for the matched laws

Use CM/README and CM/probes at 51077b86d69e8984500aeeac676e66995771dbd7.
Write $X,Y$ for the fields in $\mathcal I,\mathcal A$ under $E_m$.
Thus $|\nu(X)|=2h,\ \nu(Y)=2\chi r,\ r=h+2$, in the **same** binary
flux. All four AP seams remain on the adjoint shifts. The actual
top laws use one clipped Majorana factor including the hard spectrum
and every extra zero, with the fixed restrictions of CM. The
deterministic statements apply to any such pair in the closed
collar. The probability estimates require CF/probes (H1) and CM (P1)
under their fixed-side hypotheses. We use no mixing input.

Erase the **entire** class $\mathcal D$ of $d=V/8$ candidate links.
They are parallel to axis $\mu$ with three transverse parities fixed.
No face has two erasures and each unit four-cube has exactly one.
Keep only represented links off $\mathcal D$, called the exterior below.
This discards even the unqueried candidates. Our test uses no bin values.

## Separation and sparse errors

Write $\epsilon=1/120$. By A/gauge_weight §1 and F/anchors, each
erased link is within $2\epsilon$ in adjoint operator chord of
each of its six length-three staples. Compare exteriors after
arbitrary site frame changes. If the maximum visible represented
chord discrepancy is $u$, the missing links differ by at most
$4\epsilon+3u$. The mass-one Hermitian Wilson difference costs
at most $4\epsilon+6u$ in norm. Indeed the forward and backward
hops in each direction act on complementary spin projections,
so the norm cost per direction is the maximum link discrepancy.
Use A/plaquette_low_mode_count (2)–(3), with flat AP signs,
equivalently the WilsonFrame gap and increments in the pinned
November Gap.lean. At corrected chord cap $v$ the kernel gap is
at least $\sqrt{1-60v}$ here. Distinct indices force a positive
subspace at one endpoint to meet the negative subspace at the
other nontrivially, by dimension. The difference norm is at least
the sum of the gaps. Consequently
$$
 u\ \ge\ (\sqrt2-1/30)/6 .                                         \tag{Z1}
$$
In particular the exterior projections of the two closed index
sets are disjoint compact sets even modulo site gauges. Their laws
have total variation one. This holds for every coupling, including
after any common observed history of positive probability. The same
conclusion holds on revealing more links. It says nothing comparable
about the rank bins alone.

There is a quantitative constraint even on couplings allowing
exceptional links. In the graph joining links sharing a face, connect
two visible links directly or through a single erased link. At
sufficiently large $N$, for every pair and every alignment,

**some connected set of 3,729 visible links all have represented
discrepancies greater than $10^{-5}$.**                            (Z2)

Here and below import PI/geometry (G1) and §3 at the enlarged chord
$v=21/2500$, including its identification of the charge with the
actual index, its common sign and its congruence. These use A09,
A/cubical_index_action and their fixed-smooth inputs. We do not
derive the normalization afresh.

To prove (Z2), call the exceptional visible links bad, and take $D$
to be those links plus every erased link sharing a face with one.
Make $Z$ from $X$ by inserting $Y$ on $D$ with arbitrary compatible
fundamental lifts of its site frame changes. Faces meeting $D$ have
only good visible edges outside it, so are within $3\cdot10^{-5}$
of the corresponding $Y$ face up to a central sign. Indeed the
nearest fundamental lift chord is at most the represented chord,
by the half-angle formula. Other faces come from $X$. Thus every
face is within $v$ of a unique central sign. The resulting binary
field is closed, since the transported face product around a
three-cube is identity and $6v<2$. Also $Z$ has the index of $Y$
by the norm argument above. An erased edge outside $D$ has all
its staple links good, so the same bound $4\epsilon+6\cdot10^{-5}$
applies to the Wilson difference.

Switch components of $D$ in the original shared-face graph one at
a time. Every intermediate face comes from $X$ or $Z$, hence has
the enlarged cap with its nearest binary assignment. A component
with $l$ bad links has at most $3l$ links. A transverse visible link
touches at most two erasures through the two faces in its plane with
$\mu$. A parallel visible link can touch erasures only if exactly
one transverse parity differs, then also at most two. Thus the $l$
bad links are connected in the visible graph of (Z2).

Suppose all $l\le3728$. Each switch meets at most $15l+1$ faces and
$12l+4$ four-cubes by PI/geometry §4. For $N^2>15\cdot3728+1$ there
is an untouched parallel two-torus for each orientation, preserving
the flux periods. Therefore the index change in each switch is
divisible by four. Some switch has nonzero change by the distinct
endpoint indices. The unchanged cubes have identical local charges,
including their binary data. Applying (G1) on both sides of this
switch would require
$$
 A_v=\frac{2\pi^2}{1+5v}\le 6v^2(12l+4),
$$
impossible even with $\pi$ replaced on the left by $3.14159$.
This proves (Z2). In particular, if for every specified connected
$k=3729$ set the probability of all its links being bad is at most
$p_N^k$, then $1\le 4V(18+18^2)^{2k-2}p_N^k$ by a depth-first walk.
A coupling with such sparse errors and $p_N=o(N^{-4/k})$ is excluded.
This conclusion requires the **joint** error assumption. Small
single-link marginal probabilities need not have that property.

## A bounded local statistic on the exterior

We now construct a sum of local gauge-invariant tests and control
its absolute size. This is useful even when the exterior is seen
only in separate patches. In fundamental coordinates let $s_i$ be
the six oriented staples at a missing link, corrected by the sign of
the corresponding face so that $\|U_e-s_i\|=d_{p_i}(U)\le\epsilon$.
Use unit quaternions with Euclidean chord. Let $S$ have columns $s_i$.
Over the six-point probability simplex minimize
$$
 \|S\lambda\|^2+\kappa\|\lambda\|^2,\qquad \kappa=10^{-7}.
$$
The unique minimizer gives $P=S\lambda$. Replace $U_e$ by
$P/\|P\|$ simultaneously at every missing link, obtaining
$\widehat U$. Since $P\cdot U_e\ge c=1-\epsilon^2/2$, one has
$\|P\|\ge c$. Testing the minimum towards each vertex gives
$s_i\cdot P\ge\|P\|^2-\kappa$. Thus
$$
 d_{p_i}(\widehat U)^2\le\epsilon^2+2\kappa/c<v^2 .
$$
The replacement is also within $\max_i d_{p_i}(U)$ of $U_e$ by
the same convex average test against $U_e$ and $\|P\|\le1$.
Each new deficit is therefore at most four times the largest
old deficit in that star. The affected six-face stars are disjoint.
With $E(U)=\sum_p d_p(U)^2/2$,
$$
 E(\widehat U)\le24 E(U),\qquad \nu(\widehat U)=\nu(U).               \tag{Z3}
$$
For the index use the Wilson comparison at cost $2\epsilon$ in
one direction. No auxiliary field replaces a field in the law.

The replacement in represented coordinates uses only exterior
represented links. Choose arbitrary lifts of the six represented
staples and align signs to have positive inner product with the
first. All corrected staples are within $2\epsilon$ of one another,
so this recovers them up to a common sign. Left and right frame
changes act orthogonally, preserving the rule. The represented result
is Lipschitz with a constant independent of $N$. Indeed, for two
nearby input patches, align lifts edgewise at cost bounded by the
represented discrepancy. The length-three products then differ by
at most three times that discrepancy and the sign decisions have a
uniform strict margin. For aligned matrices $S,S'$ the two simplex
variational inequalities give
$$
 \kappa\|\lambda-\lambda'\|_2\le\|S^TS-(S')^TS'\|_{\rm op}.
$$
Normalization costs a fixed factor since $\|P\|\ge c$. Boundedness
handles discrepancies outside the small neighborhood.

On cube $K$ use PI (G1) with the fixed smoothing at $v$ and put
$z_K(U)=q_K(\widehat U)$, $e_K(U)=E_K(\widehat U)$, where $E_K$
counts one quarter of each of its 24 face deficits. Its patch
consists of the visible edges of $K$ and the staples of its missing
edge. The charge depends only on the represented completed cube.
Indeed choose lifts of its edges with all faces close to identity
by solving the binary equation on this contractible cube. Any two
such lifts differ by vertex signs and give the same integral.
Consequently
$$
 \sum_K z_K=\nu/4,\quad |z_K|\le e_K/A_v\le M_v=3v^2/A_v,\quad
 \sum_K e_K\le24 E(U).                                             \tag{Z4}
$$
This is an exterior statistic for the **sum** of the original index
density. No identity with its individual site values is used.

In maximum represented patch chord $d$ minimized over site gauges,
$$
 |z_K(U)-z_K(U')|\le C d\big(\sqrt{e_K(U)}+\sqrt{e_K(U')}\big).      \tag{Z5}
$$
For close patches, align the completed cube lifts as above, choosing
the small-face lifts at one endpoint then the nearest lifts at the
other. They remain small-face lifts by the gap between the two
central signs. Use the common local frames in the four successive
extensions of A/cubical_index_action. The curvature in a cube is
Lipschitz in those lifted edges, uniformly in cell coordinates.
Indeed these extensions use finitely many products, pullbacks in
the specified frames, principal logarithms away from their cut,
exponentials and a fixed smooth scalar cutoff. The needed coordinate
derivatives depend smoothly on the finite edge data on an open
neighborhood of the compact small-face set by the strict log margins
in PI/geometry §2. Their first edge derivatives are uniformly bounded
there after shrinking the neighborhood. The curvature difference
therefore costs $C d$ in cell $L^2$. The two curvature norms cost
$C\sqrt{e_K}$ each by the same PI cell estimate. Difference of
the two quadratic charge integrals gives (Z5). For larger $d$ use
(Z4) and boundedness of $e_K$.

## Erase additional neighborhoods under the actual matched law

Uniformly over CM's nodes,
$$
 E_m(E(X)+E(Y))\le C V/\beta .                                    \tag{Z6}
$$
Here are details for the flux dependence. Remove the common scalar
$\exp(6\beta V)$ and denote the pure corrected partition integral
by $Z(\beta)$. Then $Z(\beta/2)/Z(\beta)\le e^{CV}$. For the lower
bound use any reference of corrected chords $O(N^{-2})$. For
example use the double-wrap representative of F/anchors. For each
$i<j$ use commuting diagonal phases with angles $\pi b_{ij}x_i/N^2$
on $j$ links and $-\pi b_{ij}x_j/N$ on wrapping $i$ links, with
coordinates $0,\ldots,N-1$. Their oriented curl in $ij$ is
$\pi b_{ij}/N^2$ minus $\pi b_{ij}$ at the double wrap, zero in
other planes. Add these angles over pairs, then pull back the link
signs for the given $B$.

Fix the tree links to this reference by site gauges, choosing the
root frame and then solving recursively. Conditional on tree links
this preserves independent Haar on all other links before weighting.
Restrict those $3V+1$ links to balls of radius $\beta^{-1/2}$ about
the reference. All corrected chords are then $O(\beta^{-1/2})$,
so the shifted density is at least $e^{-CV}$ by continuity and
positivity of the collar factor at identity. This gives
$Z(\beta)\ge e^{-CV}\beta^{-3(3V+1)/2}$. For $Z(\beta/2)$ bound
the collar factors by one and retain only the temporal plaquettes
between successive time slices without wrapping. Given the temporal
links, integrate spatial links from the last slice down to the
second. Each of $3(V-N^3)$ Haar integrations costs at most
$C\beta^{-3/2}$ by the Gaussian chord integral, unchanged by a
central sign. This proves the ratio since $N^3\log\beta=O(V)$.
This is the tree and temporal-face comparison of
A/massless_source_action_range (2) applied to the pure corrected law.

Thus $G(E>u V/\beta)\le\exp((C-u/2)V)$ under normalized pure gauge.
Cauchy with CF (H1) transfers this to each top law with exponent
$(C'-u/4)V$. Use the upper factor $q^m/P(m)=e^{o(V)}$ from CM (P1)
and integrate the tail to obtain (Z6).

In addition to $\mathcal D$, erase every visible edge within graph
distance $L$ of a sampled link in the design, using minimum endpoint
distance. Call $K$ lost if its patch touches this additional erasure,
and put $z_K^\circ=0$ on lost cubes and $z_K^\circ=z_K$ otherwise.
Use the design as part of the observation. With $a,b$ the **design**
exponents, set
$$
 \eta_m=\frac{m q(1+L)^4}{\beta}+V e^{-cN}.
$$
Then
$$
 E_m\sum_{K\ {\rm lost}} (|z_K(X)|+|z_K(Y)|)\le C\eta_m .           \tag{Z7}
$$
Indeed conditional on the fields the ordered design is uniform
among actual matching labels. Outside probability $e^{-cN}$ there
are at least $d/(2q)$ of them by CM (P1). The conditional chance
of losing a given cube is at most $C m q(1+L)^4/V$ there by the
fixed patch radius and a union bound. Now apply (Z4) and (Z6).
At $m=m_*$ the loss vanishes for $L=\lfloor\beta^\gamma\rfloor$,
$0\le4\gamma<1-a-b$. The same holds whenever $\eta_m=o(1)$.
The proof needs no independence after the rank match.

On the joint remote exterior the event
$\chi\sum_K z_K^\circ>(h+r)/4$ distinguishes the two marginals
with total error $O(\eta_m)$ by Markov, since the full sums have
margin at least $1/2$. Their total variation is at least
$1-O(\eta_m)$. Even **separate** fixed patches retain a constraint.
For each $K$ observe its visible represented patch modulo site gauges
if retained and a single null symbol if lost. Give the null symbol
distance two from the retained space. Write $T_K,H_K,W_K$ for
total variation, square-root density $L^2$ distance and quadratic
Wasserstein distance of the two laws on this patch, respectively.
When $\eta_m=o(1)$,
$$
 \sum_K T_K\ge(1-O(\eta_m))/(2M_v),\qquad
 \sum_K H_K^2\ge c\beta/V,\qquad \sum_K W_K^2\ge c\beta/V .          \tag{Z8}
$$
Indeed $\chi\sum_K(z_K(Y)-z_K(X))\in[1,1+h]$ pointwise. After
erasing, the signed mean is at least $1-C\eta_m$. Boundedness
gives the TV inequality. Factor the density difference into
difference and sum of square roots and use Cauchy over all cubes.
The second factor costs $O(\sqrt{V/\beta})$ since
$(z_K^\circ)^2\le C e_K$ and (Z6) holds. For $W_K$ use (Z5) in
each optimal coupling and apply Cauchy with the same energy budget.
On null patches put the energy equal to zero. The extension of (Z5)
across null and retained data follows from (Z4). No common coupling
of all the optimal patch pairs is required.

## Exact signed comparison and the remaining correlation

Take a fair coin independent of the matched experiment, reporting
either $X$ or $Y$, with the same design. Write $\mathbb M$ for
this mixture and $F$ for the reported side's score, for instance
its posterior mean of $U_1$ given its exterior and design under
its **own matched marginal**. Include the label in this experiment
when using a side-specific score. Put $Q=\sum_K z_K$. Then
$\Phi=(4Q^2-h^2)/(r^2-h^2)$ is precisely the Q/block (B12) index
selector and equals the $Y$ indicator. It follows that
$$
 E_m(F_X-F_Y)=-4\operatorname{Cov}_{\mathbb M}(\Phi,F).
$$
This retains the full square, including repeated cubes. For a
single sum split the matched pair law by $\nu(X)=2\tau h$, using
only $\tau=1$ at $h=0$. Denote probabilities by $p_\tau$ and
the resulting fair mixtures by $\mathbb M_\tau$, omitting null
classes. On each such mixture $\chi Q$ increases from the $X$
value to the $Y$ value by $b_\tau=(r-\chi\tau h)/2\in[1,2]$.
Thus
$$
 E_m(F_X-F_Y)=-4\sum_\tau\frac{p_\tau}{b_\tau}
      \sum_K\operatorname{Cov}_{\mathbb M_\tau}(\chi z_K,F).          \tag{Z9}
$$
The $Y$ half here also uses the pair conditioning on the $X$ sign.
These scalar covariance identities extend by integration to
AC-valued scores. They follow by expanding the two coin values.

Replacing $z_K$ by $z_K^\circ$ on the right costs at most
$$
 C\sum_\tau p_\tau
 E_{\mathbb M_\tau}\left[
  \|F-E_{\mathbb M_\tau}F\|_{\rm AC}\sum_{K\ {\rm lost}}|z_K|
 \right].
$$
For centered score oscillation bounded by $B_N$ this is
$O(B_N\eta_m)$. For example the signed comparison of
$f(S)+g(S)\sum_K z_K^\circ$ is $O(1+\eta_m)$ whenever the common
coefficient $g$ is bounded in AC and $f$ integrable, by (Z4),
(Z7) and cancellation of the shared design term. For the actual
first deficit there is no such representation here. In particular
the test error in (Z7) alone does not pay a score of order $V$.
The remaining correlations of the spectral score with the exterior
charges in (Z9) may have either sign. The support and distance
obstructions exclude certain coupling arguments and give no
divergence of that signed comparison or decision of (T4).
