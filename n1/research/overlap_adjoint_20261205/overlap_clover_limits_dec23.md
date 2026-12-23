# Joint overlap distributions, all orders of volume and the reflected tensor law

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14, D01, D04, D06, D07 and D10.
Li Botao, operator. OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Use [the compact lift and all tags](overlap_clover_target_dec23.md),
[bands (5)](overlap_clover_bands_dec23.md) and
[chiral (3)](overlap_clover_chiral_dec23.md)
through **74c0c4cd57971aba92c05f52ef83c456e6678bf0**.

## 1. One functional and its restrictions

Take a fixed polygonal graph. Subdivide at collinear
endpoints, keeping a single oriented fundamental variable
on each of its $q$ distinct elementary segments. Denote
their product probability Haar law by $dW$. Reversal uses
the inverse and subdivision uses the product in path order.
For $k$ equations first, then $l$ ordinary fields, use
$M^*$ of [projection §3](overlap_clover_projection_dec23.md).
At $a\beta^{-1/40}\le m\le1$ the **field-order** limit
is zero unless $k=l$, and then
$$
 \boxed{\displaystyle
      (-1)^{k(k-1)/2}
          \det[-M^*_{i,k+j}]_{1\le i,j\le k}\,dW .}                \tag{1}
$$
The determinant of order zero is one. In source order
the exponential gives $(-1)^{k(k-1)/2}\det M^*$ by
moving the ordinary tags together. Moving the $2k$
left sources out of the field product supplies $(-1)^k$.
The positive Majorana exponent thus contributes a minus
per mixed pair relative to Wilson.

In the exterior norm of total radius at most $R$, use
total variation on both the spectral lists and the graph.
The limiting mass is on the empty spectral list. The error
in (1) is at most
$$
 C_R\left(\beta^{-1/120}
                +q^{3/2}\beta^{-1/16}(1+\log\beta)^{20}\right).    \tag{2}
$$
First subtract the deterministic matrix exponential times
the actual vacuum measure. Pushing to the graph cannot
increase the bound in bands (5). Its comparison matrix
is independent of $W$. Use [massless contacts (2)](overlap_massless_contacts_dec23.md)
on the remaining vacuum term and the bounded comparison
norm. This proves (2) for all graph multipliers at once,
also with countable tag lists of summable radii. Subdivision
consistency follows by Haar convolution and exact composition.
The same mixed contacts work on all smaller lists and all
permutations with their graded signs. The linear extension
includes the contractions at common anchor colors.

At **exact zero mass**, replace the first term of (2) by
$\beta^{-1/60}$ for the balanced restriction, including
both chiralities, by bands §2. Extra equations and odd
excess give zero. With two extra ordinary rows it also
holds if each remaining pair after any nonzero mixed
pairing has one chirality in common, by bands §3. For
all ordinary rows of a common chirality apply it at
every exterior degree on the index-zero sector and on
the full rank-restricted lists of chiral §2, by (3)
there. A restriction to index zero is made on the
undivided numerator. It retains the original denominator.

At fixed positive degree $b=k+l$ the bound on a smooth
joint test $\Phi$ gains a factor $C_b\|\Phi\|_{C^{6b+2}}$
in place of $C_R$, for the full positive window and the
fixed chiral or balanced restrictions. For a rank
restriction use only decompositions preserving it.
As in [slice limits §1](overlap_slice_limits_dec23.md),
blob **e938808b5d70171fad5248117706f18b2176841a**,
expand in a periodic box with common compact cutoffs.
In frequency shell $J$ the number of terms, restoration
of the $C^1$ factors and the Fourier coefficients
respectively cost at most
$C_b(1+J)^{4b-1}$, $C_b(1+J)^b$ and
$C_b(1+J)^{-6b-2}\|\Phi\|_{C^{6b+2}}$.
The exponent left is $-b-3$. At each term in the
permutation expansion of (1) identify the two positions
of each pair and integrate the remaining $k$ positions.
This gives the distribution on general joint tests.

## 2. Volumes and covariance

The estimates are uniform in $i\ge j+c_0$ for a large
enough fixed margin depending on the lift. This gives
both the joint limit $a\downarrow0$, $aN\to\infty$
and the limit at fixed sufficiently large physical side
$3^{i-j}$ followed by increasing that side. Compare boxes
at the same spacing, coupling and mass.

For the third order use **unmarked** coefficients.
At fixed cutoff take any weak subsequential volume limit
of the original periodic gauge lifts. By [massless state
(2)](overlap_massless_state_dec23.md),
blob **5fa7d9d5477b566f66a4ab4b3aa65c9b1fc5fcfa**,
every finite link marginal converges in variation.
All these local arrays, rays and graph products are
bounded measurable functions of finitely many links at
fixed spacing. For $m>0$ approximate the inverse uniformly
with the sign truncation and polynomial calculus of
[thermal box state §3](overlap_thermal_boxes_state_dec23.md),
blob **4d3a39923d06b5863070928c624cde65b970f997**.
Each prescribed accuracy costs only finitely many links.
For $m=0$ the unmarked restricted readings just proved
use the actual mixed contacts and the ordinary contact
of chiral §2 or bands §3. In the sector restriction
the finite-volume identity expresses the whole integral
through the *unconditioned* sea. It requires no limit
of an infinite-volume index. The uniform bounds at twice
the radius control the degree tails. At fixed spacing
an exhaustion of a summable list also has vanishing
omitted-tag tail by the bounded finite-cutoff pair kernels
on these domains. Thus (1) results as $a$ then decreases,
for every such choice. This does not imply uniqueness
at fixed cutoff or convergence there for arbitrary
discontinuous spectral multipliers.

In four-space act by the spin lift on each spinor and
the induced orthogonal two-form action on each local
plane. The spin lift preserves $C^{-1}$ by charge
congruence. Both $Y$ and $P$ transform with the same
plane action since right orthogonal multiplication
leaves $YY^T$ unchanged, including at rank loss.
The limiting matrix is $G$ times the plane metric.
In particular there is no term involving the Hodge
star, which would couple complementary planes.
Rotations may mix the electric and magnetic planes.
Transport the positions, anchors and polygon together.
The equal-anchor relation, pair diagonals, Haar
subdivisions and common color contractions in (1) are
unchanged. This proves translation and continuous
spin covariance on these labels. The lattice geometry
is constructed anew after the motion. No continuity
in the probability norm of a moving thin path is used.

## 3. Positive-time tests on the positive window

Take any finite list of words $F_i$ including the identity.
Put their graphs, anchors and supports in a common compact
region at times at least $\tau>0$, with the same margin
at the opposite seam. Use the antilinear order reversal
$\Theta$ and oriented link reflection of [radial reflection
§§1–2](overlap_radial_reflection_dec23.md),
blob **51140548d876e47fecbdc5324a7cfe54769d3a7e**.
Time is axis four. Each clover has time radius at most one.
Reflection permutes the four leaves and reverses their
orientation precisely for the electric planes. Thus on
both arrays the right action is the diagonal matrix with
minus signs on the electric planes alone. Every path
and every use of an interval is reflected together.
For the union of two halves the mixed estimates on
each separate side are unchanged by the reflection.
Mixed entries across the halves vanish by disjoint
supports. The low projection bounds apply also to
the reflected rows by the reflected real spin relation
and invariance of the sea. Take the union of the
two failure events. Graph runs in opposite halves
are disjoint.

In each half word replace $D_m$ in equation insertions
and internal corrections by $D_{m,k}$, using the first
$k=\lfloor\tau/(8a)\rfloor$ terms of the sign series
of radial reflection (1). Keep the action unchanged.
Every path in it has length at most $2k-1$, giving
strict support on its own side. Its cross subtraction
vanishes. The full omitted cross correction costs
$C\beta a^{-1}(127/128)^k$ per pair by this range,
the sign tail and $B_v^2\le C\beta$ everywhere.
After integration the truncated equation residual
and the change of the mixed kernel are respectively
$$
 \frac1a D_{m,k}D_m^{-1}(D_{m,k}-D_m)C^{-1},
 \qquad (D_{m,k}-D_m)D_m^{-1}C^{-1}.
$$
The charge transpose and spin reflection identities used
in radial reflection (1) hold for this same polynomial.
With the two row norms included, radial reflection (2)
therefore bounds the error from the full joint prescription,
for full or truncated separate corrections, by
$$
 \frac{C_R\beta}{am}(127/128)^k
             \exp\{C_R\beta(1+a/m)\}\le C_{R,\tau}e^{-c\tau/a}.
$$
Here $a/m\le\beta^{1/40}$ and $\beta$ grows logarithmically.
This estimate concerns the unmarked products.

Let $s(F)$ be (1) applied to one word and extended
linearly. For all three orders above,
$$
 \boxed{\displaystyle
 \lim\langle(\Theta F_{i,k}) F_{j,k}\rangle_m
 =\lim\langle(\Theta F_i)F_j\rangle_m
 =\overline{s(F_i)}s(F_j).}                                        \tag{3}
$$
In fact $S=C\gamma_4 r_\theta$ on spin and reflected
site obeys $S C^{-1}S^T=-C^{-1}$. Pair reversal cancels
that minus, and every surviving electric pair has two
electric signs. No mixed pair crosses the plane in (1).
The ordered diagonal Pfaffian blocks multiply and the
disjoint graph intervals have independent Haar readings.
At fixed cutoff the truncated words use finite links,
as required in §2. This proves (3). The quotient by the
kernel of $s$ has dimension one, with trivial time
translations. Neither a positive-energy excitation nor
reflection for the entire massless theory has been obtained.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
