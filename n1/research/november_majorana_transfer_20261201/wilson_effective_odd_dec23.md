# A bound for the average of two odd Wilson slabs at finite length

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270).
Wilson–Majorana C14, C18 and D10. Li Botao, operator.
OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Use the [thermal cylinder](wilson_effective_target_dec23.md),
[cuts (1)–(5)](wilson_effective_cuts_dec23.md) and
[the quantitative passage (1)](wilson_effective_passage_dec23.md)
at **9e3221bfcc88de3479a7bfd5909586add928f689**.

## 1. Two words with growing complexity

Fix an integer $b\ge8$. Let $A,B$ be invariant polynomials
on two consecutive $x$ slices each, including their intervening
links. They can occupy the whole thermal circle. Each is odd
in the fermions and even under multiplying all temporal links
on a fixed time cut by the central minus sign. Take degree at
most $N^b$ in the fundamental link entries, their conjugates
and the canonical Majorana coordinates together, with sum of
absolute coefficients at most $e^{N^b}$. The polynomials can
depend on the three transverse sizes, masses and couplings.
For the translate $B_x$ relative to $A$ put
$I=\{x:L_1/4\le x\le3L_1/4\}$. We prove that a constant
$C_b$ suffices for all sufficiently large $N$ and
$L_1\ge 16 N^{C_b N}$:
$$
 \boxed{\displaystyle
 \frac1{|I|}\sum_{x\in I\ {\rm translations}}
        \left|\frac{I^{\rm phys}[A B_x]}{Z_1}\right|
       \le e^{-N^b}+\frac{\exp(N^{C_b N})}{\sqrt{L_1}}.}            \tag{1}
$$
The integral $I^{\rm phys}$ is the undivided original one
including the gauge and Grassmann factors. We keep both
temporal holonomies. The estimate does not require a lower
bound for the odd gap.

## 2. Changing the cut for only one observable

Use [odd slabs §§2–3](wilson_cylinder_odd_dec22.md),
blob **5efaa12f5f7c225f358819012298facf55d9c545**.
Project the monomials of each polynomial separately by site
averaging and temporal center averaging. Each transfer cut
then carries a tensor of fundamental and dual slots with an
even total number for each slab. Indeed the central sign multiplies
each occurrence on this cut by minus one. Changing the cut is
a central site transformation between them. One may apply the
central averaging on every cut. The temporal Haar integration
puts precisely the joint Gauss projection with these slots at
the kinetic node, by [the temporal rule §2](wilson_static_forest_dec20.md),
blob **ef3caebca8ce644d4a52e2feec0eb4059a22662e**.
Only the Haar identity is used, independent of any size
or pressure hypothesis there. A factor of dimension two
per link occurrence is sufficient for the static tensor.
For a single entry one can put its two endpoint vectors on
the adjacent spatial multipliers. Averaging at each site
makes these maps intertwiners between the incident lists.
This can equivalently be done by inserting the projections
on both sides of a spatial map on the already invariant spaces.

Use [balanced rows (1)](wilson_joint_odd_blocks_dec14.md)
at each spatial node, in the order of the original joint
coherent insertion. A lower row uses $B_m^{-1/2}c$ and an
upper row its creation counterpart with the supplied spin
matrix. First stably put lower components on the left with
their exterior permutation sign. There are at most $2N^b$
rows and at most $2N^b$ link occurrences before rotation of
the two polynomials. All sums over spin, endpoint, orientation
and static components cost at most $e^{C N^b}$ in absolute
coefficients. Indeed each fundamental entry has two indices
of two values each, and each spin or adjoint rotation has
bounded dimension per occurrence. Integrals for the site
averages have mass one. The full spatial rows have norm
at most $C$ each. For an error at one spatial node use
Schatten Hölder on all $2N$ half steps. By cuts (2) their
product of norms divided by $Z_1$ is at most
$e^{C(N^b+N^3)}$ using the total static dimension bound
and the one seam comparison. This also applies after removing
any subset of the static slots.

Truncate the expansion of every $B_m^{-1/2}$ after
$D=N^{b+4}$ hops. The path calculation in passage §2 costs
$Ce^{-cD}$ per omitted row and $C$ in total absolute
coefficients per retained row. The replacement error,
after telescoping over all rows, summing coefficients
and taking the normalized trace, is at most
$e^{C N^b-cD}$. For disjoint enlarged slabs the two lists
on each spatial node now commute in the graded sense, so
we may group them by slab. This operation occurs **after**
the joint ordering and truncation. No original cross
contraction has been deleted for free.

At one kinetic cut keep the slots of $A$. On the two
$x$ slices of $B_x$ use the connected box of the two
transverse spatial tori joined by the intervening bonds.
It contains at most $6N^2$ bonds. Insert the projection
onto their total doubled label at most $D$. The omitted
term costs at most $e^{C N^b-D}$ by cuts (2) on an incident
half step and the previous Hölder bound. Use the original
operator norms here before decomposing the retained projection.

For the static tensor $R$ of $B_x$ at this cut the identity
$$
                     P_D\otimes1_R=\sum_{i\ {\rm copies}}J_i^\dagger J_i
                                                                         \tag{2}
$$
uses the same construction as odd slabs (2). In detail the
input representation on these bonds and slots has dimension
at most $(D+1)^{18N^2}2^{N^b}$. Every site label is at most
$2D+N^b$, and the sum of their parities is even. Join odd
sites in pairs by paths inside the box and take bond
multiplicities modulo two. Use as output bond labels an even
integer between $2D+N^b+4$ and $2D+N^b+6$ plus those parities.
At each site the incident output labels and the desired site
label sum to an even integer and satisfy the polygon inequality,
since at least three internal bonds meet there. The site
tensor therefore contains the desired representation by
the $SU(2)$ tensor rule. The two representation ends of a
gauge bond are independent. Map one input copy isometrically
onto one such copy in the gauge bonds alone and extend by
zero. These even intertwiners give (2) even if the ranges
of different maps overlap.

They integrate just these bonds. Their kernels have total
degree at most $C N^2 D$ and supremum at most
$e^{C(N^2\log(2+D)+N^b)}$ by the two point-evaluation bounds
in passage §3, expanding any static indices if needed.
Using (2) and cycling its two maps starts and ends the trace
with **no slots for the translated slab**. There can still be
slots for $A$, which will not move. In particular the trace
space at this cut is now independent of the translation.
The number of maps, all absolute sums, total degrees and
support radii in the resulting representation are bounded
by $e^{d_0}$ for sums and $d_0$ for degrees and radii, with
$$
                              d_0=N^{3b+20}.
$$
For example the total degree of the truncated rows is at
most $C N^b D$. All bounds are uniform in the spatial length.
The maps for translates can be selected by translation
from one common choice inside the box.

## 3. Moving the translated insertion

Keep the fixed operators and half steps in their original
order. The trace starts with one of the $J_i$ and ends with
its adjoint. Split each term into fixed slice parities.
Suppose the combined translated map currently on the left
of a half step removes the translated slots on its right.
Pass just this map through that half step by passage (1).
The new half step on the left has no translated slots.
Move the passed map through the adjacent fixed spatial map
with its actual parity sign. This is allowed while the
enlarged supports remain disjoint. Multiply it by the
existing translated spatial map there. The product removes
the next list of translated slots. The intertwiners can
be commuted in this order on the full spaces first and
then restricted to the appropriate joint singlets. They
act trivially on each other's static indices. Repeat the
operation through all $2N$ half steps, ending with the
adjoint of $J_i$.

Here are uniform choices for these operations. At stage $r$
bound the moving map by $d_r$ in passage §1. Use
$u=N^2 d_r$ and take, for an absolute sufficiently large $C$,
$$
 d_{r+1}=\left\lceil C N^7 d_r \log^2(2+N^3d_r)\right\rceil .
                                                                         \tag{3}
$$
This bounds the new data, the product with the next original
translated map, and cumulative support enlargement. The
unchanged original factors, the external sums and the slot
dimensions cost at most $e^{C N d_0}$ in total, including
Hölder on the other half steps. The moving map's internal
sum is already paid in passage (1). Thus the error at the
step is at most $e^{C N d_0-N^2 d_r}$ in the normalized
trace. These are telescoping errors. They are not passed
through the later approximations. All errors together with
those in §2 are at most $e^{-N^b}$ for large $N$.

In (3), while $\log d_r\le N^2$ the increment of $\log d_r$
is at most $C'\log N$. Starting at $(3b+20)\log N$ gives
$\log d_r\le C_b' N\log N<N^2$ through $2N$ by induction.
The support requirement in (1) is sufficient on increasing
$C_b$. At the last cut the translated factor is odd,
has no slots and is the translate of a single bounded
local operator $F$ commuting with gauge transformations.
Each remaining trace has form
$$
                       \operatorname{Tr}(\rho_A F_x).
$$
Here $\rho_A$ includes $1/Z_1$, all $2N$ half steps with
only fixed slots and all fixed insertions. It is independent
of $x$, need not be positive, and has trace norm bounded by
$e^{C N d_0}$ by Hölder. The operator norm of $F$ is at most
$e^{d_{2N}}$. All signs from reordering are fixed by the
parities, independently of separation.

Color the translations in $I$ into at most $C(1+d_{2N})$
classes with disjoint translated supports in each class,
using the maximum number of intersecting translates plus
one on the spatial circle. For complex phases $\alpha_x$
and such a class $J$ the canonical anticommutation relations
and commutation of disjoint gauge kernels give
$$
 \left\|\sum_{x\in J\ {\rm translations}}\alpha_x F_x\right\|^2
                                  \le 2 |J|\|F\|^2 .
$$
Indeed bound the norm squared by the anticommutator with
the adjoint, whose cross terms vanish. This holds before
restriction to the same fixed slot space and hence on it.
Choose phases aligning the traces, sum over the classes
by Cauchy–Schwarz and include the external coefficient sum.
Since $|I|\ge L_1/3$ and $d_{2N}\le N^{C_b' N}$, increasing
$C_b$ proves (1). Nothing here takes a thermodynamic limit
at a fixed transverse size.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
