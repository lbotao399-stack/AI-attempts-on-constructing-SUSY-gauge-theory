# A physical Wilson current on an occupied spacetime slice

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201, Wilson–Majorana C14
at E07, E10, E12, D02 and D03. Human operator Li Botao.
OpenAI Codex GPT-6 /root, 22 December 2026 UTC.
Input main **e77fdbf7f94cf078c2657e5dc89205ca62dc325d**.
The spacetime readings on this branch are at
**3ac0cfb5c8db0c3bccabff36fc9de9412d4f3ce2**.

## 1. A bounded static list at either end

Keep [isolated current (1)–(3)](wilson_spacetime_current_dec22.md),
including the original signs, mass, $\tau=Z_1^{1/N}$,
$B=vF$, $K$ and the projection on the Wilson cylinder.
At each of two cuts allow a separate list $R$ of static slots,
with bounded total doubled spin. Write
$G_R=B^{1/2} K^{1/2}P_{{\rm G},R}$ with the spectator identities
understood. The original bounds (1),(2) of that proof hold with
$G_R$ on the left and **the original neutral $\tau$** on the
right. Indeed cylinder (2) there bounds every irreducible trace by
$Z_2\le2Z_1$. On adjoining a spin $s/2$ and its dual at the ends
of one bond the total multiplicity is at most $\dim R$ independently
of $s$. At one end each coupling with a bounded original label $l$
has at most $1+l$ outputs, counting each once. Decompose the
original factors first and multiply the bounds over the sites.
The two ends are distinct. The one-bond compression therefore
costs at most $(2\dim R)^{1/N}\tau$ in Schatten $N$-norm.
All sums over electric shifts are exactly those of isolated
current §1. The contracted angular row commutes with the static
copies and preserves the joint invariant spaces. For example
$$
      \|G_R X(f)\|_{2N}^2
       =\|G_R X(f) X(f)^\dagger G_R^\dagger\|_N
       \le C\tau\|f\|_2^2                                          \tag{1}
$$
by the same anticommutator and positive sandwich. Neither $B$
nor a derivative has been commuted past a noninvariant endpoint.

## 2. The central insertion and all product rules

Use one term of the short part of
[spacetime forest §§1–4](wilson_spacetime_forest_dec22.md).
The number of active arms and all labels are bounded at fixed
degree. Each arm is time monotone and has span less than $N$.
The fixed local factors can first be written as individual bond
matrices and site rows, at bounded cost. With $\Lambda\le H_0$
the total number of occurrences of spatial links, counting
doubled spin and local multiplicities, is at most $C(1+H_0)$.
This is a count **after** the fusion. Temporal matrices including
repetitions can keep separate slots on a transition. Thus each
static list has bounded total doubled spin.

Insert the full $S_\mu/g$ at time $t$, with spatial sum and weights
$f(u)$, at any ties with those other terms. Apart from the fixed
Fourier and local coefficient costs, the absolute reading divided
by $Z_1$ is at most
$$
  C\left(\sqrt\beta\,\|f\|_2+
        \beta^{-1/2}(1+H_0)\|f\|_\infty\right).                    \tag{2}
$$
In the long part we use the previous fixed-site bound with
exponential damping. No exponential damping is asserted in (2).

For the magnetic leaves use the joint coherent integral at $t$.
All the other fixed rows may share the very same sites.
The pointwise row norm of the magnetic sum is bounded by
$C\sqrt\beta\,\|f\|_2$. The remaining color maps in this slice
have bounded operator norms, as in
[physical paths §1](wilson_holonomy_paths_dec21.md).
In detail, a path traversing the slice supplies a spatial matrix
between its two cut slots, including the identity for a straight
temporal passage. An ending or starting path gives the corresponding
row or column. Multiple paths and local terms use tensor products
and permutations. Fixed endpoint tensors require at most a fixed
number of components to be evaluated individually. Thus there is
one term per path contraction, without a sum over colors for
every time step.

For a temporal leaf first fix all other temporal matrices. As in
[the ordered expansion §§1–2](wilson_spread_contacts_dec19.md),
the derivative giving that leaf acts on the original convolution
alone. In particular it does not differentiate the other temporal
matrices, even on the same link. The derivative in the spatial
variable at time $t$ can pass its own convolution half. The
remaining site rotations integrate against the entire original
tensor list on that cut. This gives $P_{{\rm G},R}$ at that cut
between the two half convolutions. The derivative is on the
central side, before any restriction of its separate components.

Move it to the side of the matching annihilator or creator. With
any other coherent rows present, a matching lower row can still
be moved to the far left of the lower list and a matching upper
one to the far right of the upper list, with the exterior
permutation sign. The coherent formula places these as the
original canonical operators on the respective outsides of the
multiplication. This movement is before vacuum compression, so
it neither multiplies separately compressed rows nor drops tie
terms. The other original site rows have constant coefficients
after their spatial maps have been made explicit. For each
of the finitely many spin and orientation terms the surviving
outside sum is precisely a contracted $X(f)$, up to fixed signs
and spin matrices. Commute it with its own kinetic half and
joint projector, using the contraction of the color index at the
same endpoint. Apply (1) or its adjoint to this half. The
remaining multiplication between $B^{-1/2}$ on the two sides
has bounded norm by joint compression.

The commutator with the middle multiplication must be retained.

* A derivative on the scalar magnetic density or on the spatial
  hopping exponent has the same linear or three-row form as in
  isolated current §3. At every center the coefficients are
  bounded by $C\sqrt\beta$ and $C/\sqrt\beta$ respectively.
  Move the entire odd block through the other substituted rows
  by the exterior rule of [joint compression (3)–(5)](wilson_joint_odd_blocks_dec14.md)
  and compress just once. The block sum costs at most
  $C\sqrt\beta\|f\|_2$ by the summable spatial anticommutator
  kernel. The other boundedly many rows have bounded norms.
* A derivative on the other spatial map can hit a fixed local
  bond or any occurrence on an active arm. Differentiating a
  spin-$k/2$ matrix costs at most $C k$ in operator norm.
  For any specified occurrence there are only boundedly many
  possible current centers. Keep the original current gluino
  among the jointly inserted rows. Summing these terms costs at
  most $C(1+H_0)\|f\|_\infty/\sqrt\beta$.

No temporal matrix was expanded into components at every interior
cut. Central half costs are bounded by $C\sqrt\tau$ times the
indicated estimates. To avoid even a fixed constant per unchanged
cut, use the following precise bound elsewhere. A list of dimension
larger than one has norm cost at most
$(2\dim R)^{1/(2N)}\sqrt\tau$ per half by §1, and an empty one
costs exactly $\sqrt\tau$. Tensor contractions between the two
static lists have norm at most one away from the bounded number
of endpoints and local insertions. Hölder over all $2N$ halves
then costs at most $C\tau^N=C Z_1$, proving (2).

In particular with bounded physical front profile and weight
$a^{1/2}$ as in [the readings §1](wilson_spacetime_readings_dec22.md),
even the sum over **all** times costs at most
$$
 C a^{1/2} a^{-1}
      \left(\sqrt\beta\,a^{-3/2}+
                         \beta^{-1/2}(1+H_0)\right)
                \le C a^{-2}\beta^D .                             \tag{3}
$$
This estimate is before paying for positions of the other labels.
In the free breaking identity their link and gluino variations
cost at most $C a^{-1/2}\beta^D$ by spacetime forest §2.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
