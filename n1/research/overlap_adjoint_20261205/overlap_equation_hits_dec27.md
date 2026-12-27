# The elementary contacts of the differentiated overlap operator

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 27 December 2026 UTC.
Input main **3d8c32204ee840a776acbda52310da3ed6335503**.

Use the selected massless SU(2) adjoint Majorana half-overlap,
periodic gauge, four antiperiodic spin axes, fixed smooth collar,
trivial imposed center and zero angle. Keep the positive exponent,
fixed orientation, all saturations and original single denominator.
Use the hypotheses of the cited adjoint estimates, including those of
[November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.

* [Odd (1)–(8)](overlap_equation_odd_dec27.md)
  **eb2617f87a52fc28c5c80def4ffeed5c94dbc218**.
* [Cells (1)–(7)](overlap_equation_cells_dec27.md)
  **af4875a1a1c794cbd60fcc41e5de0e926ca04fb3**.
* [Force §§1–2](overlap_equation_probes_dec27.md)
  **2a14b6a39709291d7d5ad7706f4b17b7ab90ba9b**.
* [Rows §1](overlap_complete_breaking_dec26.md)
  **5a929d45142dc5b2042a37236fb186f63c0bc7cb**.
* [Supercurrent (9)–(9a)](overlap_supercurrent_separated_dec25.md)
  **c7243f773b7215c5e43a3654569860108ad099b8**.
* [Breaking Lemma 1](overlap_schedule_breaking_dec26.md)
  **0992360b2935d173f30409d694a615f25f76e188**.
* [Support §§2–3](overlap_regulator_support_dec27.md)
  **23f311b25a13055655190bd1f424938a5f5b4290**.
* [Kernels §2](overlap_occupied_rotation_dec24.md)
  **9b74dea22bc3b6cf0aa8807c834afbf127780494**.
* [Words (1)–(5)](overlap_occupied_words_dec24.md)
  **72170af7001bbbb355ebe1409d7f09eb4df5b1f1**.
* [Marked (6)](overlap_marked_identity_dec26.md)
  **42e7bd87deb31f5a72dc61563e70c0e81b69614a**.
* [Joint (2)–(5)](overlap_coincident_marks_joint_dec26.md)
  **a3348140cdf037f67baf19cd973978ded77665be**.
* [Number (2)–(6)](overlap_coincident_marks_local_dec26.md)
  **63265d27875b070485be750f12df15deb2480396**.
* [Source §§2–4](overlap_coincident_marks_source_dec26.md)
  **4a7b02bd999b354ad9bae84ba4b2abece8858b4b**.
* [Graph §§2–3](overlap_microscopic_marks_graph_dec26.md)
  **634e9b24acb79b9589793c1cc9b97306c9a27d8e**.
* [Passage (2)–(6)](overlap_coincident_marks_passage_dec26.md)
  **07ba6c3577f121e5e19d18a2696a878d1976f1ef**.
* [Cover (1)–(7)](overlap_coincident_marks_cover_dec26.md)
  **87856cdc0193ef70861945142f15425da0555f2b**.
* [Retained (1), (7)](overlap_joint_schedule_variation_dec26.md)
  **12bdbf486f0432f8c14c37b4f4e2107536bf0b27**.
* [Local §2](overlap_joint_schedule_local_dec26.md)
  **b2fa9955f2a05b98345fa2e6112b989148dfae21**.
* [Step (3)–(4)](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Limits (1)](overlap_schedule_limits_dec26.md)
  **6cb1cb6755310124994ad9b99596bf95b2c66336**.


## 1. Which coefficient survives

Keep all the measurements of Cells §1 at fixed
period $d$ and observing level $t$. Use one
insertion of $Z_N b_{\rm overlap}(f)$ from
Rows, the sixth part, with the full smooth
spin test $f$ and $Z_N=k_1/(a_N\Lambda_N)$.
Use also either restriction by the common
neutral root test of Support §2. Write
$a=a_N$, $M=a_0/a$, $y=x_N$ and
$h_c=\lceil y^{4/3}\rceil$, $D_*=\lceil y^6\rceil$.
Both chiral components are included.

Use the degree-three part in **field** order
before fine centering. With $X$ replaced by
an odd column $e$, its value is
$$
 \begin{split}
 \mathcal Q(\xi)=
    -\frac{Z_N g^2}{4 h_Nt_N}
       \sum_{\substack{o\\\mathrm{microscopic\ sites}}}
         f(ao)\,
           \gamma^\nu e^i(o)\,
           e^T C(\mathcal X_{\nu i}(o)D)e ,
       \qquad e=C^{-1}F^T\xi .                                    \tag{1}
 \end{split}
$$
Here $F$ and $\xi$ are the stacked equation
matrix before $D$ and its sources in Cells,
$C$ is the charge matrix and $D$ the massless
half-overlap. The Clifford and link-derivative
indices use the Euclidean metric and the
orthonormal adjoint metric of Supercurrent
(9). Use exactly its two-link derivative,
coupling $g$ and slot and link units $h_N,t_N$.
A root restriction multiplies the summand.
There is no new factor of $1/2$ on the
two ordered matrix slots. The two one-letter
contributions of Supercurrent (9a) remain
in the full insertion.

Use $\nu$ for the coefficient measure on
the measured graph $W$ and retained history
$A$ as in Cells. Let $\nu^0$ omit the **direct**
incidences of the physical slots with the
elementary rows, retaining all other terms.
Write $\nu^\varnothing_{t,N}$ for the original
unmarked centered output measure on $A$,
i.e. with neither physical nor elementary
slots prescribed. Use $\widehat Z$ of Cells
and probability Haar $H$ on original links.

Here is a polynomial $\mathcal L_N(W;\xi)$
in the equation sources. Resolve them onto
the finest requested fixed ternary cells as
in Number §1, retaining the transposed
connectors on $W$ in each cell source.
The polynomial is zero if there are no
equation sources. In (1) do the following
operations, in order.

1. Use the block chains of Breaking, Lemma 1,
   through length $\lceil\sqrt y\rceil$ with
   the derivative on one factor. Keep triples
   of slots in the same cell with all three
   path lengths from their last common vertex
   less than $h_c$. Use the tree **inside**
   that cell. Spin signs stay with each
   transport.
2. Strip off the common adjoint prefix. For
   its three entries in the order of (1)
   use
   $$
       \int \operatorname{Ad}(g)_{i i'}
               \operatorname{Ad}(g)_{j j'}
               \operatorname{Ad}(g)_{k k'}\,dg
                  =\epsilon_{ijk}\epsilon_{i'j'k'}/6              \tag{2}
   $$
   in the oriented orthonormal color frame.
   Here $dg$ denotes probability Haar on
   $SU(2)$ and $\epsilon_{123}=1$. Indeed
   the spin-one summand of the tensor square
   is the antisymmetric square, with
   multiplicity one. The invariant tensor
   has squared norm six. Preceding common
   rotations preserve this tensor.
3. With the external corner connectors
   factored out, take the **original unmarked
   vacuum mean** of the remaining singlet in
   the fine links, including the derivative
   kernel and any stated root restriction.
   This uses the original gauge weight and
   the empty occupied coefficient, with the
   same denominator $\mathcal Z$. Restore
   the corner connectors on the three factors
   of $\xi$ in their order.

This prescription is coefficientwise on a
polarized list. It is also compatible with
restriction to a coarser set of measured cells
in the limit, as specified in §4. With signed
permutation into the chosen order,
$$
 \boxed{\displaystyle
  \big\|\nu-\nu^0-
    \widehat Z(W;\xi,\eta)\,\mathcal L_N(W;\xi)
              \big[(W_*H)\otimes\nu^\varnothing_{t,N}\big]
      \big\|_{\rm TV}
           \le C_{t,d}\exp(-c\,y^{1/5}\log y).}                    \tag{3}
$$
Here $\eta$ are all ordinary sources.
The order in the tensor product places the
coefficient of the single physical mark
first as in Joint. No convergence of the
individual coefficients of $\mathcal L_N$
is assumed. We have, for every $\delta>0$,
$$
             |\mathcal L_N(W;\xi)|_{\rm coeff}
                    \le C_\delta\exp(C_\delta y^\delta).           \tag{4}
$$
The bound is on any of the finitely many
coefficients for the fixed grids, uniformly
in $W$. In (3) one can instead use the
exact fully shifted (1) inside the original
integral, with the remaining elementary and
output terms on the same draw. This alternative
removes no one- or two-slot contact.

To check the algebra, introduce the auxiliary
odd column $\theta$ of Joint (3) on the
physical stencil and take its ordered
derivatives. In Cells notation put
$r=\sqrt a\,V^T\eta$ and $z=B_t^T\zeta$
for the ordinary and centered output columns.
The part in $\theta$ reads
$$
         \exp\big(\theta^T C^{-1}(F^T\xi+r)\big)
                      \Phi(\Psi;\theta+r+z).                      \tag{5}
$$
Indeed the physical self form and its mixed
output form were removed by centering,
including on the three letters. The combined
equation correction is external to the
physical coefficient. On a cubic monomial
the extraction on three factors
$\theta^T e$ in that order gives minus the
ordered product of the three $e$'s.
The coefficient in operator order from
Supercurrent (9) has the opposite sign to
the cubic in field order. Their product
gives exactly (1), also following directly
by applying Marked (6) to the single field
polynomial with its odd source. On unshifted
letters keep their operator order. A
coefficient with a missing kernel line must
still use the top form in $\Phi$.
No equation shift, contraction or noise
can supply it.

## 2. Contact count

Use the cutoff at $\lceil y^2\rceil$ blocks
first. At fixed root the absolute sum over
all terminal slots and chain coefficients,
including $Z_N$, costs at most
$C_\delta M^{1/2}\exp(C_\delta y^\delta)$.
For lengths at least $l$ one can include
$C e^{-c l}$. This follows from Force §2
and the differentiated block expansion
of Breaking, Lemma 1. The trace in (9a)
uses the same bound. With at least one
shifted slot specified the cost summed over
possible roots satisfies the same bound
with a smaller $c$, since it costs at most
$C(1+l')^4$ roots at length $l'$.
All bounds on chain sums here take norms
**after** forming the blocks of Kernels.
By Retained (1) the tail past $y^2$ is
negligible to every power of $a$, including
all fixed site and letter counts. These
bounds hold on the masks since their
values are at most one. The polynomial
costs of Step and $O((1+\log y)^2)$
length in the elementary cutoff powers
below are absorbed in $a^{-\epsilon}$
for arbitrarily small $\epsilon>0$.

Set aside the two elementary polynomials
as in Cells §2. Count $m$ remaining paths,
$k\ge1$ contacts with physical letters,
and $p\le k$ of these contacts from
equations. At most three slots are hit.
All $k$ contacts are within $C(1+y)^2$
of one another in periodic fine units.
Keep this constraint where useful. At
an available path use Source §2, with
the single physical window, all the fixed
slots and the first-column windows excluded.
Its mean is zero, with error smaller than
any specified power of $a$. In particular
one can expand in all fixed positions
before this use. For the remaining paths
Cells (3)–(4) give exponent at least
$$
        m/2+\mathbf1_{\{m\ {\rm odd}\}}-p-1/2                       \tag{6}
$$
apart from the stated losses, and add
$3/2$ per output incidence. Here $-1/2$
is the root cost. Each hit on a slot has
already used one of the $m$ endpoints,
so there is no further volume for the
physical row.

For $p=0$ this suffices. For $p=1$
the cases with $m\ge3$ suffice. At $m=1$
the interval argument of Cells §3 works
unchanged, with the possible two residual
coordinates in the excluded window and
Retained (1) on these coordinates on the
discarded ends. At $m=2$ with no output hit
the residual list is odd. Indeed from the
one or three original slots remove $k$
and add $m-k$ ordinary slots. Thus Odd (3)
pays the possible loss $1/2$ in (6).

For $p=2$ the cases with $m\ge5$ suffice.
At $m=4$ use Odd (3) again when no output
is hit, paying the loss $1/2$. At $m=3$
with no output hit and $k=3$ there are
only $C a^{-4}(1+y)^C$ choices by proximity
of all hits, with exponent
$3+5/2-1/2-4=1$. If $k=2$ there is one
remaining coordinate of the row and one
ordinary coordinate in $\Phi$. When their
distance is at most $M^{1/8}$, count at
most $C a^{-4}(1+y)^C M^{4/8}$ choices,
still giving exponent $1/2$. Else Retained
(1) gives the additional gain
$C y^{2\varepsilon}M^{-2(3/2-\varepsilon)/8}$
with $\varepsilon=10^{-9}$ at fixed $t$.
This pays the case of exponent zero.
An output hit at $m=3,4$ suffices by (6).

The two cases left are $m=p=2$ and $p=3$.
In the latter all three letters are used.
Treat the resulting (1) first with any
further paths. Its three sites at fixed
root and their weights give the bound (4)
already in absolute coefficient cost
by $M^{1/2}a^{9/2}(d/a)^4\le C$.
For estimates of the **additional** paths,
hold those three paths fixed as part of
the measured walks. Their lengths cost
at most $C/a$. Availability and (4) of
Cells for the other paths, with no root
cost left, show that every nonempty such
list costs at most $C_\epsilon a^{1-\epsilon}$.
The ordinary half form aside from one has
the same bound by Cells §2. The term still
to be estimated is (1) times the unmarked
output, then multiplied by $\widehat Z$.


## 3. The two- and three-slot projections

For $m=p=2$ use the total bound for the
remaining single slot averaged over translates
of the root. Odd (2) gives
$C_\delta M^{-3/2}\exp(C_\delta y^\delta)$
for that average, uniformly at each relative
offset. One can take the absolute suprema
of all the gauge coefficients first, with
their exponentially summable bounds at
those offsets. Thus the price summed over
the two contacts is at most
$$
   C_\delta a^3 M^{1/2}(d/a)^4 M^{-3/2}
                   \exp(C_\delta y^\delta)
      \le C'_\delta\exp(C'_\delta y^\delta).                        \tag{7}
$$
In both this case and (1) discard chains
longer than $\lceil\sqrt y\rceil$, at cost
$C e^{-c\sqrt y}$, taking $\delta=1/10$
in the preceding estimates. Each remaining
coefficient window has radius at most
$C\lceil\sqrt y\rceil$, also with the
common root mask.

Exclude roots for which two shifted sites
belong to different cells and roots within
$200D_*$ of a measured walk or corner.
The counts are at most $C a^{-3}(1+y)^C$
and $C a^{-1}(1+y)^C$, respectively, using
all periodic representatives. For (7) use
Odd (3) on the indicated subset instead
of the averaged estimate. The costs are
bounded by $C a^{1/2}$ for both cases.
This argument includes a common shifted
site and a site exactly on a face.

Within one cell let $v$ be the last common
vertex of the two or three shifted paths.
By Source §4 they form a tree and their
remaining lengths from $v$ are the one-norms
of the displacements. Thus any two lengths
differ by at most $C\lceil\sqrt y\rceil$.
If the maximum is at least $h_c$, all
lengths are positive and at least $h_c/2$
eventually. In the first split at $v$
there is a branch used by **one** of
the paths, also for three paths, since
a partition of three into two or more
positive parts has a singleton. This
path has no further common bonds with
the others. If the maximum is at least
$2D_*$ use the last $D_*$ bonds on that
branch in Source §2. They miss $W$ and
its single Haar mean is zero with the
arbitrary power error.

For smaller maxima the common prefix
has length greater than $D_*$ by the
corner exclusion. Its last $D_*$ bonds
are away from the measured walks. Use
one average there, with Cells (6) for
two and (2) here for three. In the first
case this leaves the metric at the corner
and the metric at $v$ with divisor three.
In both cases retain the original order of
the remaining factors. The contraction is
gauge invariant, including the remaining
slot when there is one. Apply Graph §3
on the resulting window of radius
$C(D_*+\lceil\sqrt y\rceil)$ to separate
$W_*H$ from the measure on $A$, with any
requested power error. All slot and
gauge expansions have polynomial cost
and this radius is eventually smaller
than $\lfloor a^{-1/100}\rfloor$.
The external connectors, factored out
before this step, can be restored on $W$.

For maxima between $h_c$ and $2D_*$
use the above single branch in Odd (7)
on the remaining slot, and Passage §4
with empty physical and slot lists as
in Number §2 on the pure gauge term.
All kernel coefficients are in the
excluded window. The other transports
are held on the complement. For Odd (7)
the number of relative path patterns
needed before summing translated roots
is polynomial in $1+y$. To verify this,
fix the relative site offsets of the
slots and $v$. Each has $C(1+D_*)^4$
possible values relative to the first
site. Decompose the path from the root
of the cell by ternary digits in descending
place value. For places $3^l\le 4D_*$
all low digits are fixed by the residues
of the endpoints modulo the least power
of three greater than $4D_*$. For higher
places a whole nonzero digit run cannot
fit in a suffix of length less than
$2D_*$. Thus at most one partial such
run occurs, necessarily first, with
one of four directions and length less
than $2D_*$. This determines the suffix
up to translation, also when the start
is at a completed digit. In particular
there is no exponential count of words
of length $2D_*$. Retain lifts on seams
or put the signs in the bounded coefficients.
For each pattern take the allowed subset
of translations including any restrictions
on $v$. The segment choices are common
translations on each first-step residue.
The number of residues is $L_N^4$ with
$L_N=a_{N-1}/a_N$, paid by Step.
The sums over the block chains use the
absolute block estimates of §2 within
each such geometry. With $\delta=1/10$
the final errors are bounded by the right
side of (3), using (7) for the powers
at two slots. Only now take absolute
values in the ordered position sum.

## 4. The short singlets

Restore the omitted near-walk roots in
the projected short terms by the same
counts as in §3. The projected entry
for two hits has one original centered
slot, a contracted color tensor and
the two transported tails. Include
the differentiated chain and the
incident tests. For three hits it is
the gauge singlet of §1. In either case
insert it with one square-zero variable.
Its supports have covers of size
$C(1+h_c/b_N)$ at radius
$b_N=\lceil(\log y)^2\rceil$.
Indeed use covers of the chains, walks
and local tests, including the fixed
thickening of each chain block.
For six derivatives and second moments
pay a fixed polynomial in $1+y$ from the
transports and the exponentially summed
chain bounds in §2. On a failed test use
the held value. A restricted root retains
its actual tests including the negative
decisions, as in Support §2.

Apply Cover §§2–4 as in Number §3. The
initial slot count is one or zero, at
most two as in Cover (6). An odd variable
paired with an odd word is even in the
marked algebra. The joined list has the
same single distinguished occurrence,
the same ordered slot estimate and
ordinary cover reserves on the other
vertices. A raw single letter uses just
one of the two allowed ends. For zero
slots include any constant at identity
in the extracted number from the start,
using its corrected indicator terms.
With $m_*=\lceil\log_2(2y^{2/5})\rceil$
the total over anchors after $m_*$ steps,
including scalars, costs at most
$$
 C_\delta a^{3p/2} M^{1/2}(d/a)^4
     \exp\{C_\delta y^\delta+C y^{14/15}
                                 +C(1+\log y)^2\},
                  \qquad p=2,3 .
$$
Here $p$ is the number of hits. The
exponent $14/15=4/3-2/5$ is the initial
cover cost. The bound thus costs
$C_\epsilon M^{3/2+\epsilon}$ for two
hits and $C_\epsilon M^\epsilon$ for three.

At two hits no scalar is possible by
oddness. The remaining linear interval
has total-root cost
$C_\epsilon M_{t,N-m_*}^{-7/2+\epsilon}$
by Local §2 with no child count. At
three hits use exponent $-3+\epsilon$
for the nonscalars with their constants
extracted. These estimates use
$\log M_{N-m_*,N}=o(\log M)$ by Step
and the product of pre-ratio constants
as in Number §3. Since the output volume
at $t$ is fixed, Limits (1) gives errors
$C_\epsilon a^{2-\epsilon}$ at two hits
and $C_\epsilon a^{3-\epsilon}$ at three
after decreasing the intermediate losses.
At three hits the sum of extracted numbers
multiplies the exact unmarked measure.
Testing on the empty output and integrating
over $A$ identifies that number up to this
last error as the interacting vacuum mean
in §1. Indeed the original auxiliary laws
have mass one and the empty unmarked
coefficient integrates to one in vacuum
units. Restore the mean on the full output
by Retained (1). This gives (3) and (4)
and also the assertion with (1) itself.

Finally the exact term (1) on a sublist
uses just its original stacked equations,
including the connectors of the actual
widths. Thus it restricts identically.
If one changes the finest fixed grid in
the description of $\mathcal L_N$, the
two prescriptions on the common list
differ after insertion by at most the
sum of their errors in (3), by comparison
to this same exact term. This is a
statement in the coefficient measure,
without pointwise division by a gauge
or fermion density.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
