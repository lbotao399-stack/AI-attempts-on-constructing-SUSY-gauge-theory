# Simultaneous changes on empty Wilson transport segments

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201, Wilson–Majorana C14
and C18. Li Botao, operator. OpenAI Codex GPT-6 /root,
22 December 2026 UTC. [Input and task](wilson_cell_target_dec22.md).

## 1. A bound independent of the number of turns and overlaps

Use the physical thermal integral $I$ and $Z_1=I[1]$. Set
$a=(36\cdot3^j)^{-1}$, $N=36\cdot3^{2j}$, $\beta=4/g^2=4\log N$
and $|m|\le1/2592$. Keep the original Wilson action, negative
Majorana exponent, charge divisor, temporal antiperiodicity and
periodic spatial spin and gauge links. Use either of these domains.

* On the cylinder of [transport (1)–(3)](wilson_cylinder_transport_dec22.md),
  blob **3ef4e8aff63e638617b7dfaf1e1bb391ecbdc22f**, keep the whole
  mass interval and $L_1\in N\mathbb N$, $L_1\ge L_*(N)$.
* On the cube use the closed complement of the open interval (2)
  of [the one-loop bound](wilson_orbit_window_dec22.md),
  **c091996901e9760cfd0c1d77ab36bff1b28ce1dc**. In this case take
  $L_1=N$. More generally on cubes the proof uses just $Z_2/Z_1\le2$,
  where $Z_2$ has one additional antiperiodic spin in direction $x$.

In both cases use (2) of transport in the time and $x$ directions.
On the cube the proof of that estimate in transport §2 applies
at $M=D=N$ without its long-side hypothesis. It is the
[one-sign estimate (1)](wilson_holonomy_reflection_dec20.md)
when transferring in time. For transfer in $x$ use the original
antiperiodic time as the second axis. Only the final conversion
from $Z_2$ to $Z_1$ uses the stated restriction.

Take $p$ unit site fermion rows and the following two collections
of matrix entries between unit vectors.

1. On selected disjoint straight segments $i$, of lengths $L_i$ strictly
   below the period of their axis, use the actual ordered products
   in nonzero doubled spins $k_i$.
2. On other coordinate-monotone paths $j'$ of span below each period,
   use doubled spins $l_{j'}$, allowing repetitions, common bonds,
   inverses and deterministic group matrices in place of any links.
   No actual bond of the selected segments is used in these entries.

The fermion rows have deterministic coefficients. Write $d_l=1+l$,
and $\Lambda=\sum_{i\ {\rm selected}} k_i L_i$. For the whole product
$\mathcal O$, with any fixed fermion order, we claim
$$
 \boxed{\displaystyle
 |\!I[\mathcal O]\!|/Z_1
 \le 2 C^p
    \prod_{j'\ {\rm other\ paths}} d_{l_{j'}}^2
    \prod_{i\ {\rm selected}} d_{k_i}^2
                                      e^{-c\Lambda/\beta}.}         \tag{1}
$$
In particular the power on an **other** path is independent of
the number of places where it meets other paths.

Use the unsplit slots of [physical paths §1](wilson_holonomy_paths_dec21.md),
**bb582516ba10c90b42c5e15c4318db4e70070ff0**. In transfer along either
axis, read each path forwards, reversing and conjugating the matrix
entry when needed. On a transition take the tensor product of all
representations using that link. Fixed matrices on a transition
can be put on the adjacent slice, carrying their index across the
transition by a trivial representation of the same dimension.
Do the same for a string of constant factors. On each intervening
slice the tensor product of all matrices, rows and columns is
contractive in the color slots. The coherent insertion costs
$C^{p_t}$ for $p_t$ rows on that slice, by
[the joint bound (4)](wilson_holonomy_halves_dec20.md),
**2874f7bb66d4e43911922641c0cf020a94342e8f**, at zero displacement,
also with the rotated signs. There is no species or separation
restriction on this compression.

For clarity, let $d$ be the product of the dimensions of all
carried slots on one transition, and $q$ the sum of the selected
spins crossing it. Decompose the unselected slots at each bond into
irreducibles. No selected slot couples to another slot on its own
bond. The trace of the $M$th power in this cut space is the direct
sum of static traces with multiplicities whose sum is at most $d$.
Thus it is at most $d Z_2 e^{-4c M q/\beta}$ by transport (2).
Use the $2M$-norm of each adjacent half on this entire space.
For a deformed half the bound in §1 of the joint reference holds
with $d Z_2$ before the root, since the full static character has
modulus at most $d$. This last bound needs no additional dimension
for the number of irreducible copies. The undeformed other slots
are untouched by the deformations. The product of all the dimension
prices in one circle is at most
$$
 \prod_{\text{cuts}} d^{1/M}
     \le\prod_{j'\ {\rm other\ paths}}d_{l_{j'}}
                    \prod_{i\ {\rm selected}} d_{k_i},
$$
since each monotone path crosses any cut at most once.

Let $\Lambda_0,\Lambda_x$ count the selected lengths with spin along
time and $x$ respectively, and put $\Lambda'=\Lambda-\Lambda_0-\Lambda_x$.
Real transfer gives the two penalties $e^{-4c\Lambda_0/\beta}$
and $e^{-4c\Lambda_x/\beta}$, with the parity operator on the $x$
seam when transferring in $x$. In time transfer displace just the
selected $y,z$ segments by $\kappa/\beta$ in the coherent directions
of transport §3. The middle slice estimate, the modulus on both
neighboring kernels and the rank-one resolutions give the third
bound with extra dimensions $\prod_{i\ {\rm selected}}d_{k_i}$
and exponential
$$
 \exp\!\left[-\kappa\Lambda'/\beta
       + (C\kappa^2/\beta)
                \sum_{i\ {\rm selected\ along}\ y,z}L_i\right].
$$
Here all static dimensions were already paid on the cuts, including
the displaced halves. Take $\kappa$ sufficiently small and the
geometric mean of the three bounds in $Z_2$ units. This proves (1)
with a single factor two, also for zero selected length.
All estimates are on integrated words.

## 2. Cutting several products at once

Suppose a straight segment of length $L$ is used in its entirety
or not at all by each carrier path, with no other use of its links.
On the *insertion only*, write the group argument for that product
as $V$. Decompose the evaluation at its actual value $U$ by
$$
 f(U)=\int f(V)\,dV+
  \sum_{\substack{n\ge1\\{\rm doubled\ spins}}}d_n
    \sum_{\substack{i,j'\ {\rm matrix\ entries}\\
                    \text{in spin }n/2}}
      D_n(U)_{ij'}\int\overline{D_n(V)_{ij'}} f(V)\,dV.              \tag{2}
$$
The two subscripts here label entries in an orthonormal matrix basis.
All Haar measures are probabilities. Apply (2) on any set of mutually
disjoint eligible segments. At fixed polynomial order these Fourier
sums are finite. For the first term integrate the fresh variable
exactly. This also replaces any larger product $A V B$ by independent
Haar when only that whole product is read. Here $A,B$ can be arbitrary
group matrices held fixed during the fresh integration.

For the second term retain the fresh unitary **in every carrier**
and apply (1) to the additional entry $D_n(U)_{ij'}$. One such
selection costs, beyond the carrier prices in (1),
$$
             \sum_{\substack{n\ge1\\{\rm doubled\ spins}}}
                     d_n^5 e^{-c nL/\beta}
                   \le C e^{-c L/(2\beta)},\qquad L\ge\beta.        \tag{3}
$$
This is simultaneous on all the chosen segments. It also holds
after integrating some first terms, whenever the remaining carriers
are monotone subpaths with the same dimension budget and no further
uses of the selected bonds. The integral and the original Wilson
weight have undergone no replacement.

## 3. A segment of an observed product

Keep the Fourier norm $\mathcal A_s$ of
[the spacetime forest (1)](wilson_spacetime_forest_dec22.md),
**d90de782b464879a31b0d82470380e1d4d6e1453**. It sums the absolute
values of all entries tested against the conjugate observed matrices,
with the product of weights $d_l^{1+s}$ over the observed edges
of doubled spin $l$. A zero label costs one. Suppose an observed
edge has a straight part of length $L\ge\beta$ used by no other
carrier or local insertion. Split its matrix at that part. The
two outer parts, their end sums and the Fourier weight cost a fixed
power of $d_l$ depending only on $s$. Thus all its nonzero labels
together cost at most $C_s e^{-c L/(2\beta)}$ by (1), with an
adjustment of $c$ allowed throughout. The same estimates apply to
conjugate entries.

If there is no such free part, select just one bond at which the
other carriers use in total at most $p_e$ units of doubled spin,
including local link factors with multiplicity. Apply (2) including
its constant term on that bond. Every occurring spin satisfies
$n\ge(l-p_e)_+$, by the tensor product rule even for inverse entries.
The original carrier now contains a fixed matrix on that bond.
The added entry in (1) therefore has a summable price even at $L=1$.
For some fixed integer $D_s$ the total cost including the observed
carrier, all its entries and Fourier weights is at most
$$
 \sum_{\substack{l\ge0\\{\rm observed\ spins}}} d_l^{3+s+2}
    \sum_{\substack{n\ge(l-p_e)_+\\{\rm bond\ spins}}}
            d_n^5 e^{-cn/\beta}
      \le C_s\beta^{D_s}(1+p_e)^{D_s}.                              \tag{4}
$$
Sum in $l$ first, up to $n+p_e$. The remaining sum of powers against
the exponential has the indicated polynomial cost. This argument
is used only on disjoint bonds, apart from (3), where no local
insertion uses a selected segment. When (4) is used, split any local
matrix products into bounded-degree factors before making the
replacement, so that (1) applies with deterministic rows.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
