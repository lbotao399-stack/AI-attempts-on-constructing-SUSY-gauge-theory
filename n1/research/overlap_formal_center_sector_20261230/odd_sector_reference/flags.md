# A uniform obstruction to the smaller all-good boxes

These are finite statements for every equal side $n$ and the
actual fundamental gauge variables. They do not require a sign
gap, a smooth limit or any renormalization estimate. Write
$r_p=\|1-(-1)^{B_p}U_p\|$ for the corrected chord. At any vertex
$x$, take the four oriented length-$n$ holonomies $Q_i$ based there.
Put
$$
 E_{ij}=\|Q_iQ_j-(-1)^{b_{ij}}Q_jQ_i\|,\qquad
 R_{ij}(x)=\sum_{p\text{ in the }ij\text{ plane through }x} r_p.
$$
Then $E_{ij}\le R_{ij}(x)$. Move each of the $n$ steps in the
second direction past the $n$ steps in the first on the lifted
square. Every swap costs exactly its corrected face chord after
the sign is applied, by unitarity of the common prefix and suffix.
Every face of that plane occurs once. The XOR of the $n^2$
corrections is $b_{ij}$ by closedness and the period convention.
This proves the comparison without commuting the plaquettes.

## 1. A dimension and sign proof

For every rank-four $b$, at every basepoint,
$$
              \sum_{i<j} E_{ij}\ge1,\qquad
                      \max E_{ij}\ge1/3 .
$$
To prove it, adjoin $Q_0=1$ and the zero column of $b$,
and use unit quaternions as vectors in real dimension four.
Their chord is the fundamental operator distance. Conjugation
by $Q_i$ takes $Q_j$ within $E_{ij}$ of
$(-1)^{b_{ij}}Q_j$, with $E_{ii}=E_{i0}=0$. When row $i$
distinguishes columns $j,k$, preservation of the inner product
therefore gives
$$
             2|\langle Q_j,Q_k\rangle|\le E_{ij}+E_{ik}.
$$
In a nonzero real dependence of the five vectors take a coefficient
of largest absolute value, at $j$. Dotting with $Q_j$ shows that
the sum of the other four absolute inner products is at least one.
Subtract column $j$ from all the other columns of the augmented
binary matrix. The four differences are a basis, since the
original columns were zero and a basis. A nonzero determinant
term supplies a bijection $i\mapsto k_i$ of the four rows with
the other columns, distinguishing $j,k_i$. Summing the last
inequality over this matching uses each undirected edge at most
twice. Edges meeting $j$ occur at most once from the first
column and once from the second. An edge not meeting $j$ occurs
only in the second, in at most two orientations. There are at
most six nonzero terms, since for $j\ne0$ each column sum has
at most three, and for $j=0$ the first is absent. This proves
both bounds. See [Twists.lean](Twists.lean) for the signed walks,
matching and abstract norm proof with a supplied dependence.

## 2. Sharp aggregate chord and compulsory flags

We can strengthen both conclusions by using the quaternion
product. Write $v_i$ for the imaginary three-vector of $Q_i$,
$a_{ij}=E_{ij}/2$. For $b_{ij}=0$, $a_{ij}=|v_i\times v_j|$.
For $b_{ij}=1$, $a_{ij}^2=1-|v_i\times v_j|^2$ by the
parallelogram identity for $Q_i Q_j,Q_j Q_i$.

If all bits are one, normalize the four $v_i$ to unit vectors.
A zero vector would already give some $a_{ij}=1$.
Then $a_{ij}$ dominates the absolute normalized dot product.
A real dependence in dimension three as above gives some row
of off-diagonal absolute dot sum at least one. Thus
$\sum a_{ij}\ge1$ over unordered edges and $\max a_{ij}\ge1/3$.

Otherwise exactly one of the three perfect matchings is present,
by $h=1$. Take a missing edge from each other matching. They
share a vertex. Relabel to make them $ij,ik$ and write the
present matching as $il,jk$. Then
$$
 (1-a_{il})(1-a_{jk})\le
 \sqrt{1-a_{il}^2}\sqrt{1-a_{jk}^2}
 = |v_i\times v_l|\,|v_j\times v_k|\le a_{ij}+a_{ik}.
$$
For the last step bound $|v_i\times v_l|\le |v_i|$ and use
$|v_i||v_j\times v_k|\le
 |v_k||v_i\times v_j|+|v_j||v_i\times v_k|$.
After normalization this is the triangle inequality for the
operator distance between orthogonal projections onto real
lines, equal to the sine of their angle. Zero vectors give the
inequality directly. Consequently $\sum a_{ij}\ge1$ and for
$A=\max a_{ij}$ also $1-A^2\le2A$, so $A\ge\sqrt2-1$.

For all odd labels the result is
$$
 \sum_{i<j} R_{ij}(x)\ge2,\quad
 \max R_{ij}(x)\ge 2/3,\quad
 \sum_p r_p\ge 2n^2,\quad
 \sum_p r_p^2\ge 2/3.                                                \tag{19}
$$
Indeed each plaquette occurs for $n^2$ choices of basepoint and
there are $6n^4$ plaquettes. In particular the Wilson price
$\sum_p r_p^2/2$ is at least $1/3$ before any clipping. The
aggregate chord bound is sharp over unrestricted links. Use
the double-wrap representative in both constructions below,
pulling back by the common link cochain of F/anchors 19–24
for a general representative. Flip
one bit complementary to any present bit. The new form has
even parity and admits Pauli seam holonomies (Topology/FlatHaar
§1 and Flat). Use those same links against the **original**
correction. Exactly $n^2$ faces have chord two, the rest zero.
This extremizer is outside the physical gauge support.

Take a threshold $\tau$ with $n^2\tau<2/3$, and a cap
$r_p\le C$ on every face. Each basepoint has some plane with at
least one failure $r_p>\tau$. If such an array exists then
$C>\tau$. In fact that plane needs at least
$\lceil(2/3-n^2\tau)/(C-\tau)\rceil$ failures. Counting over
basepoints and also using the total chord,
$$
 \#\{p:r_p>\tau\}\ge n^2
 \max\left\{1,\left\lceil\frac{2/3-n^2\tau}{C-\tau}\right\rceil,
                    \frac{2-6n^2\tau}{C-\tau}\right\}.             \tag{20}
$$
At least one sixth this number of sites are flagged, by assigning
each failed oriented face to its origin. This applies with
$C=2$ on arbitrary arrays, or $C=1/120$ on the bare support.
Thus at the first periods both A's original first-box size and
Resonant's polylogarithmic intermediate side have **empty**
all-good domain for odd $b$ after large delay. Indeed
$n^2\tau_s\to0$ there. The regular part alone cannot witness the
physical integral on either box. The hard repair threshold
$t_{\rm rep}$ of A/occupied_repair is fixed before delay and
may be much larger than $\tau_s$. The obstruction does not
force a hard repair or rule out the separate repaired cap.

## 3. The true order of the required resolution

The field in [bands](bands.md) proves sufficiency of a maximum
chord of order $n^{-2}$, including the physical support and
minimal kernel after the F onset. Among links in one common
Cartan this maximum is optimal. In any plane of nonzero period,
the corrected angles in $[-\pi,\pi]$ sum to $\pi\bmod2\pi$
by cancellation of the periodic raw curls. So some absolute
angle is at least $\pi/n^2$. Its chord is at least
$2\sin(\pi/(2n^2))$.

Even the order $n^2$ of the number of flags can occur on the
positive gauge collar, if no kernel condition is imposed.
For Cartan links use angular cap $c$ and angular threshold
$0\le t<\pi/n^2\le c<\pi$ (chord $2\sin(t/2)$).
Each active orientation needs, on each parallel plane, at least
$K=\lceil(\pi-n^2t)/(c-t)\rceil$ bad faces. For each such
orientation choose the same $K$ positions on its two-dimensional
torus. Set corrected angles there to
$(\pi-(n^2-K)t)/K$ and on the rest to $t$. Remove $\pi$ at
the double wrap to get a raw angle array of sum zero. Solve
for periodic real link angles by summing each column in the
first coordinate and compensating its column sum on the last
row by a primitive in the second coordinate. The latter closes
since the total is zero. Extend constantly in both spectator
coordinates and add the solutions over active orientations.
This attains the count while respecting the cap. With zero threshold,
$K=377$ spots of angle $\pi/377$ on each active plane suffice
at large side. Their midpoints lie strictly inside both bump
balls since $\pi/754<1/240$. These examples concern flags and
positive gauge density only. They carry no asserted lower bound
on $c_1$. In (10)–(14) it is the smooth dispersed reference
that supplies the minimal-index comparison.
