# A common subsequence for arbitrary monotone paths and a test against uniqueness

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270).
Wilson–Majorana C14, D02, D04 and D10. Li Botao, operator.
OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Use [the thermal domains](wilson_thermal_rows_target_dec23.md),
[the position norm](wilson_thermal_rows_series_dec23.md) and
[the three explicit path types](wilson_thermal_rows_frames_dec23.md)
through **1992afa0f65b356d95bc6475d17f11bec71c8f60**.
The bound and the subsequence construction below permit arbitrary
monotone paths on the stated grid. The explicit formula for
the limit along the whole sequence uses the three path types.

## 1. The remaining bounded kernels

Fix any sequence of masses and periods in the allowed domains.
Fix a countable family of deterministic tag prescriptions.
A prescription specifies the type of odd variable, a component,
a physical grid width as in the target and a path at each
site of each cutoff. Allow different choices interleaved in
a single word, depending on both the tag and the site. In
particular the paths need not stabilize with refinement.
Use any fixed compact box in the lift. We may exhaust by
integer boxes and finite lists of widths.

For an ordered list of $k$ equations and $k$ ordinary rows
and a permutation $\pi$ assigning their partners, use one
fine site $v_i$ per pair. Let
$$
   K_j(v_1,\ldots,v_k;W)=
      \mathcal I\!\left[
         \prod_{i=1}^k
              (R_{i,v_i} C^{-1}R_{k+\pi(i),v_i}^T)
                      \right]\!(W).                                   \tag{1}
$$
Here $j$ is the cutoff of the target, the product is of
the requested component entries, $C^{-1}$ uses the given
spin and color spaces, and $\mathcal I$ still divides the
full signed integral by $Z_1$. Use the finest-grid observation
of any fixed finite list of edges in that box. Omitted variables
are integrated. Assign (1) to the product of half-open fine
physical cubes anchored at $av_1,\ldots,av_k$. Use a box whose
boundary is on the fine grids or extend to such a box before
restriction.

For each integer $s\ge0$, uniformly in positions, by
[paths (2)](wilson_thermal_rows_paths_dec23.md) with $2k$
carriers and no selected interval,
$$
         \sup_{X_1,\ldots,X_k}\mathcal A_s(K_j)
                                  \le C_s^{1+2k}(1+2k)^{D_s}.       \tag{2}
$$
In particular the constants are uniform in the paths. They
can depend on the support and finite grid. Nothing here
treats the signed integral as a probability.

Apply weak star compactness in $L^\infty$ of the $k$ physical
positions to each gauge Fourier coefficient. The predual
$L^1$ is separable, so bounded sets admit subsequence
extraction. Take **one** diagonal subsequence for all boxes,
finite ordered lists of the countable prescriptions, pairings,
edge lists, spin labels and matrix entries. The limiting
coefficients are those of an essentially bounded position
kernel with the same (2). Indeed take each finite weighted
sum of absolute values, writing it as the supremum of real
parts with phases from a countable dense subset of the circle.
Its bound passes by integration against every nonnegative
$L^1$ test. Remove the union of the countably many null sets,
then increase the finite sums. The Fourier series converges
absolutely there and defines a continuous function of $W$.

For any $L^1$ position test, not just a countable set of tests,
the integrated kernels converge in $\mathcal A_s$ for **every**
fixed $s$. After keeping spins at most $J$, this follows
from the finitely many weak star limits. The remaining norm
costs at most $(1+J)^{-1}$ times the bound in (2) at $s+1$
times the test norm. Hence all bounded measurable tests of
the chosen gauge variables are allowed. The same kernel
is obtained for the ratio with the vacuum because the latter
converges to one with its inverse. Restriction of box, deletion
of observations and composition of collinear edges agree in
the limit. For composition first test against continuous
functions of the products, pull them back to the refined
list, and use the exact finite identity. Equality of the
resulting finite measures gives the claim for measurable
tests. Product Haar is preserved by subdivision. This
uses the common subsequence even when some prescriptions
involve a finer physical grid.

## 2. Distributional and exterior limits

In field order evaluate a smooth joint test $\Phi$ on the
pair diagonal $X_{k+\pi(i)}=X_i$ and integrate it against
the limiting kernel of (1) in the $k$ positions. Sum with
sign $(-1)^{k(k-1)/2}\operatorname{sgn}\pi$. This is the
balanced limit. The discrete pairing uses a factor $a^4$
per pair, exactly the volume of the corresponding fine
cube. Replacing the point test by its cube average costs
at most $C_{k,s} a\|\Phi\|_{C^1}$ by (2). All other degrees
vanish by the equation identity and series (2). Thus no
limit distribution acquires a further component on an
intersection of different pair diagonals. This conclusion
uses the bounded position kernels and includes the terms
with several pairs at one lattice site.

For unit bounded continuous one-row tests in a fixed box
and grid, the multilinear coefficients also converge as
an exterior series at any fixed summable radii over a
countable list. For clarity take any finite part first.
In source order each matching contributes one minus per
pair in (1) with its exterior signs. The estimates for
$k,p$ of series (1) at the total radius $R$ give a summable
majorant independent of the sufficiently large cutoff.
At a fixed degree, terms touching a tail of total radius
$\epsilon$ cost at most $C_{k,p,R}\epsilon$ by summing
the marked tag first, or by the same placement count with
that one radius sum replaced by $\epsilon$. The finite
limits therefore exhaust the countable series. The discrete
graded permutations, deletion of unused tags, linearity,
complex conjugation of coefficients and simultaneous change
of color frame pass by the same identities before taking
limits. Complex conjugation here is of the finite readings.
An operator adjoint after positive local reconstruction
requires further work.

## 3. Taking the long-period limit first

There is a second allowed limit order on the cylinders.
Fix $j$ and $m$ first, use the same lifted paths and observation
list in a fixed bounded region and take $L_1\to\infty$ along
multiples of $N$. Then take $j\to\infty$ with the three
other physical periods $3^j$ and the same mass choices as
above. The same subsequence assertion holds, and for the
three prescribed paths the explicit contact limit holds
without extracting any subsequence, in both orders.

Indeed transfer in $x$ using the positive singlet operator
$T$, parity $U$, largest eigenvalue $\lambda$ and top
projection $P$ in [cylinder parity (1)–(5)](wilson_cylinder_parity_dec22.md),
blob **2a28e6e8e13566af345503a96fb270e42eab5ce3**.
That result gives $UP=P$, and
$(T/\lambda)^n\to P$ in trace norm at this fixed cutoff.
Each Fourier entry of our fixed slab with an even insertion
can be averaged over gauge rotations first. The resulting
gauge-invariant polynomial replaces a finite number $w$ of
consecutive transfer factors by a bounded operator $A$.
To see boundedness, take both end cuts outside the polynomial.
Expand the finite Grassmann polynomial into the coherent
slice matrices in the frame of cylinder parity §2, with the
original spin rotation. Their entries are bounded on the
compact slice at this fixed transverse size, by invertibility
of the frame there. Link entries on crossing bonds are bounded
multipliers inside the compact kernel integrals, and the
singlet projections at the ends are contractions. All interior
slices involve finite Fock spaces and finitely many integrals
of bounded entries. This gives a bounded integral kernel
between the end slices. No estimate uniform in $j$ is needed
for $A$. With the parity cut outside the slab the ratio tends to
$$
 \frac{\operatorname{Tr}(U A T^{L_1-w})}{\operatorname{Tr}(U T^{L_1})}
       \ \longrightarrow\
              \frac{\operatorname{Tr}(A P)}
                           {\lambda^w\operatorname{Tr}P}.
$$
Odd readings are zero. Thus all Fourier coefficients converge
at fixed cutoff. For fixed observations (2) and its $s+1$
version upgrade this to Fourier norm convergence, using the
same truncation for the surplus terms by paths §2 and finite
position expansion. The bounds are uniform in $L_1\ge L_*(N)$.
Hence the series and frame estimates pass to this first
limit and give the indicated second limit. This procedure
does not interchange the transverse cutoff with an estimate
of the odd spectral gap.

## 4. Why a general unique connector law would fail

Take unit tests in the interior of a single fixed physical
cell at one width. Choose the spin components and common
color with nonzero entry of $C^{-1}$ and a common nonzero
real smooth bump. Use a four-run equation. On even $j$
use the same ordinary path and on odd $j$ use the six runs.
The two possible field limits of the pair, after integrating
the gauge variables, are
$$
               (C^{-1})_{ij'}\int f(X)^2\,d^4X,\qquad 0 .
$$
Here $i,j'$ denote the chosen spin components and $f$ the
bump. These unequal values follow from
[the table and (2)–(3)](wilson_thermal_rows_frames_dec23.md)
along the respective subsequences. The example uses
permitted monotone paths and the same vacuum and parameter
sequence. It precludes a claim of full-sequence convergence
for all cutoff-dependent choices. The explicit three-type
limit assumes fixed physical choices per smeared tag. More
general paths have the common subsequential kernel result,
without identifying all those kernels or a nonzero separated
interaction.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
