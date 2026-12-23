# An entire signed source estimate with equal periods and arbitrary search mass

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270).
Wilson–Majorana C14, C18, D01–D04 and D10.
Li Botao, operator. OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Use the [original cube and field factors](wilson_slice_target_dec23.md)
through **5e9ae4417ce869cab4c7235f9b70d722b884e6b1**.
Work on a fixed compact physical box inside a lift with a fixed
positive margin. All constants below are uniform in $m$ and the
allowed periods, and may depend on the box. All site and component
norms use the supplied counting and spin-color metrics.

## 1. Observable and size of its support

On each time slice partition the spatial lattice into cubes of side
$$
 b=3^{j-\lfloor\sqrt{\log N}\rfloor}.
$$
All formulas concern sufficiently large $j$. Use any fixed origin of
this grid on a slice. The physical diameter tends to zero. Write $R_v$
for adjoint parallel transport from site $v$ back to the lower corner
of its spatial cube, read in a common orthonormal color frame at that
corner. The following prescriptions are allowed separately in every
cube and at every time.

* From corner to site run in the three positive directions in any
  fixed order, using the three offsets as lengths.
* Alternatively read the three offsets in descending ternary places.
  At each place run the three digits times the place value in the
  chosen order, as in the spatial part of a descending tree.
* After the very first nonempty run any continuation in the cube
  avoiding the bonds of that run is allowed. The continuation may
  be chosen using the other spatial links on that slice. Use a
  measurable gauge-invariant choice of the remaining path for
  gauge-invariant fields. The run itself and the partition into
  groups below are deterministic.

Use the same $R_v$ for equations and ordinary fields and for all tags
at that site. The root frame must be independent of the bonds of
each first run, in the sense of being a function of the other links
on the same slice. For an explicit gauge-invariant choice use two
spatial plaquettes at the corner in the negative coordinate directions
in two distinct planes. Use their imaginary quaternion vectors in
the adjoint metric. Take the ordered orthonormal frame obtained by
Gram–Schmidt, completed by the oriented normal. Under a site rotation
the frame rotates in the adjoint. Its transpose after the transport
therefore gives gauge-invariant row components. These plaquettes miss
all positive initial runs. Their vectors are nonzero and nonparallel
almost everywhere by varying one private link of each plaquette with
all others held fixed. The exceptional set has product Haar measure
zero, also for every undivided source coefficient at each cutoff.
There one may put the rows equal to zero. The basis is used only
to read components, with no derivative of the chosen frame. Its
radius adds at most two bonds to the support.

At each site the ordered fields are
$$
        a^{3/2} R_v(D_W(m)\lambda)(v),\qquad
        a^{5/2} R_v\lambda(v).
$$
For now insert each tag with a deterministic test bounded by one,
summing over its own sites in the box. Use left exterior tags, equation
tags $\xi$ first, then ordinary tags $\zeta$. In the corrected
exponential the equation–equation block is removed at the links.
For equation test $f_i$ and ordinary test $f_{j'}$ the mixed entry is
$$
 M_{ij'}=-a^4\sum_{v\ {\rm common\ sites}}
                      f_i(v)^T C^{-1} f_{j'}(v).                    \tag{1}
$$
Here the color contraction is by the supplied identity in the root
frame. Indeed $R_v R_v^T=1$ and the charge acts on spin only.
The left-source sign in (1) is opposite to the field-order sign.
By the [ordered equation identity](wilson_critical_products_dec21.md)
every equation must consume a different ordinary tag. Thus the
normalized series $H$ equals $\exp(\xi^T M\zeta)$ times the normalized
series of ordinary fields alone. The exponential factors out of the
gauge integral because (1) is deterministic. The ordinary integrals
are undivided Pfaffian minors before the single global division by
$Z_1$, retaining every singular configuration. The link dependence
of $R_v$ does not enter Grassmann integration by parts.

## 2. A time interval on either side of just one ordinary tag

Write $A_p$ for an ordered normalized coefficient of $p$ ordinary
fields in field order. Allow also scalar multipliers of modulus
at most one on $q$ specified slices, each using any spatial links
of its own slice. They need not be separated from each other.
Here $q$ can grow. For $p\ge1$ we prove
$$
 \boxed{\displaystyle
 |A_p|\le C^p\left[(p+q)\frac{d}{\sqrt{\log N}}+N^{-1/4}\right].}     \tag{2}
$$
One always has the bound $C^p$, and odd $p$ gives zero.

Resolve the $p$ time sums. At one time the spatial counting norm
of a tag is at most
$a^{5/2}(C/a)^{3/2}\le C a$, even when its transports depend on
the links. Thus a time assignment costs at most $(C a)^p$
by [the joint coherent insertion (1)](wilson_thermal_lift_dec20.md),
blob **0dd9605ab9c1788c4d4d0d6ed35510a37d6f1eb8**, and trace
Hölder on all its gaps. Use one coherent insertion for every
coincident list. There are at most $C/a$ possible times per tag.
Let
$$
                J=\lceil 16N/\sqrt{\log N}\rceil .
$$
Select the first tag. If its time lies at cyclic distance less than
$J$ from any other tag time or specified slice, use the preceding
bound directly. Fixing the other times leaves at most
$2J(p-1+q)$ choices in this case. Hence the total here costs at most
$C^p (p+q)d/\sqrt{\log N}$. Assignment of the original order to
the temporal order costs only an exterior sign.

On every remaining assignment there is a gap at least $J$ on
both sides of the selected tag, with the single-slice convention
of [grid (1)](wilson_thermal_grid_dec20.md). In each cube group
its sites by the first nonempty run, using its first axis and
length, with the following modification for the three-run path.
For three runs, discard the strip where the first offset is
below $L=\lceil\beta^3\rceil$, and use the initial $L$ bonds
as the common run in **one group** for that cube, irrespective of
the full first length. For a descending path retain
every group whose first nonzero place is at least $L$. There
are at most six groups per place. Use its initial $L$ bonds
as well. The entire omitted set per cube has at most
$C L b^2$ sites. For the descending rule all three offsets
there are below $3L$. The number of cubes meeting the box on
one slice is at most $C(ab)^{-3}$. Thus the omitted row has
counting norm at most $Ca\sqrt{L/b}$. After the time sums this
costs at most $C^p N^{-1/4}$ since
$\log b=\log N-O(\sqrt{\log N}+\log d)$.

For each group the common adjoint of the first $L$ bonds occurs
**once**. All remaining coefficients of that group are independent
of those bonds, including the root frame. Split the two color indices
of this matrix. Each term is a bounded matrix entry of the adjoint
times an ordinary spatial row of norm at most
$C a^{5/2}\sqrt{\#\{\text{sites in the group}\}}$. The Haar
average of the entry is zero. The other time slices are completely
unrestricted in this step. By grid (1) its expectation costs,
besides the row norms and $C^p$, at most
$$
       4\delta_L^{J/N},\qquad
       \delta_L\le C(\beta^{31/32}/N+e^{-cL/\beta})
                         \le N^{-1/2}.
$$
For clarity, the two sides of the selected slice each supply
$J$ powers of the physical transfer. In subtracting a fixed
left translate, one high-frequency projection of the spatial
circle occurs on one of those sides. Its normalized Schatten
cost with the $J$ powers is at most
$(\operatorname{Tr}\rho_s P)^{J/N}$ by grid (2), with $\rho_s$
the spatial state and $P$ the high projection. The probability
bound is [path (6)](wilson_thermal_path_dec20.md),
blob **cd073306d9c0c65d87e03decc7053c9dac9c0b3f**.
Average the translate against Haar. This step uses the thermal
estimate with the original divisor throughout the mass cap.

The sum of the squared row bounds over groups is at most $C a^2$.
By Cauchy–Schwarz the total single-tag bound after summing groups
is at most
$$
  C a\,\sqrt{(1+\log b)(ab)^{-3}}\;e^{-8\sqrt{\log N}}
                 \le C a\, e^{-5\sqrt{\log N}} .                    \tag{3}
$$
Indeed the log price from the side $b$ is at most
$(3\log3/2)\sqrt{\log N}+O(\log\log N)$.
All time sums now cost at most $C^p e^{-5\sqrt{\log N}}$,
absorbed by the first term of (2). This proves (2). No
independent translation of the observations was taken.

## 3. All exterior orders and collisions

For radii $r_i\ge0$ with sum at most $R$ use the sum of absolute
coefficients weighted by the products of their radii, denoted by
$\|\cdot\|_r$. Include the same multipliers in $H$ as in §2 and
write $H_\emptyset$ for their normalized reading without fields.
Then
$$
 \boxed{\displaystyle
 \|H-H_\emptyset\exp(\xi^T M\zeta)\|_r
       \le C_R\left[(1+q)\frac{d}{\sqrt{\log N}}+N^{-1/4}\right].}   \tag{4}
$$
Indeed the sum of the weights of $p$ distinct ordinary tags
is at most $R^p/p!$. Sum (2) from $p=2$. The quadratic
exponent has norm at most $C R^2$ by (1). Submultiplicativity
gives (4). The same absolute majorant gives the assertion
for countable summable lists. Neither a pointwise inverse
on the gauge fields nor a bound on $Z_2/Z_1$ enters.

The gap and the grouping are both necessary for this proof.
Two equal times give no decay in grid (2). A product of two
identical adjoints on one run has a nonzero invariant part,
since its contraction by the color metric gives the identity
at every link. This is also why (1) survives. A separate
estimate would be needed for arbitrary equal-time products
with singular tests on that time diagonal.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
