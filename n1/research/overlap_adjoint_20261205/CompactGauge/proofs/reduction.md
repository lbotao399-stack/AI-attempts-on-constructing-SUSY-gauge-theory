# All incident sets and their intersections

## Completion of the remainder

Use (3) of [the raw decomposition](incident_rows.md).
Let $S$ be the even source exponent on all as yet unused
labels with their separate square-zero variables, and $W$
a separated exterior polynomial list, possibly with
internal contacts. One may also keep the separated auxiliary
tests with the stipulated margins of [the equation estimate](equations.md).
Insert the distinguished remainder $G_N$ with its own
sources exactly once. There exist diagonal terms $H_{A\cup B}$
for all unused subsets $B$, including the empty set, with
$$
 \omega\left(\left(G_N+
       \sum_{\substack{B\\\mathrm{unused\ subsets}}}
             H_{A\cup B}\right)e^S W\right)
                 =O_{D_0,\Phi,W}(K_N H_N^{-1/20}).                \tag{1}
$$
On the left the subscript of $H_{A\cup B}$ denotes a source
set, on the right $H_N=a_0/a_N$ is the scale ratio.
The term for $B=\varnothing$ is numerical. Field terms
for $B\ne\varnothing$ have the cost (2) of
[the decomposition](incident_rows.md) times $K_N$, on
their enlarged set, with field weight plus profile orders
at most $w_{A\cup B}$.

Indeed run the [collision construction](collisions.md)
with $G_N/K_N$ as one insertion, retaining all its profile
positions. On the singleton its linear arrays already
have the additional $M_{s,N}^{-1/20}$ at every level.
Run only the scalar Taylor rule on these arrays. On
a larger set there is just one part carrying this gain.
The homogeneous multiplier in the new units is bounded
by $C_j L^{-1+\eta/2+1/20}\le1/4$ as in the
[calculation with a variation](equations.md).
At the ascending step the additional weight is increasing.
Use the same reference for all complements of the
distinguished source as in their original prescription.
This gives the field bound. An unhit special path acts
with its original open estimate. An unhit special
linear source acts by its smooth shift. There is no
new initial term involving that linear source from
this operation. A remainder with independent central
legs uses (1) of [the open transfer](mixed_jets.md)
including the simple unit. Winding changes use the
**combined** remainder with its gain, and not its
separate projections. At fixed side the marked scalar
Taylor tail is bounded by
$$
 C K_N\sum_{\substack{0\le s\le N\\\mathrm{levels}}}
 H_s^{-9/10} M_{s,N}^{-1/20}\le C' K_N H_N^{-1/20}.
$$
This gives (1) first with the central-child placement.
The marked coefficient in the reference log has this
bound too, by the finite sublist formula, uniformly for
translations in the first cell. Use [the scalar change](translations.md)
also on this occurrence. This step preserves (1) with
the new *averaged* marked scalar counterterms and with
the original $S$. It is the reference which is averaged.
The exterior is never translated inside a conditional
logarithm.

More explicitly, a scalar with derivative order $k$ on
set $I$ has coefficient bounded by
$C_\eta K_N H_N^{w_I-k+\eta}$ on the uniform mesh, with
$0\le k\le w_I$. Indeed a level contributes at most
$C_\eta K_N H_s^{w_I-k+\eta/2}$ by the Taylor argument,
and averaging translates gives the same coefficient
per physical volume. In an integrated prescription
one may have the integral itself or a measure inside
the cell repeated at every site with this total variation
per volume. For example a closed pure cycle with $j$
spin edges has $w_I=4-j$. Its Taylor coefficient
of order $k$ is bounded on a shell of radius $r$ by
$C r^{k+j-4}$ by [the cycle estimate](free_graph.md).
Summing down to $a_N$ gives the same bound. Each
original singleton subtraction and its derivative
similarly have polynomial price. In a common lifted
chart replace the periodic mesh by its mean times
the diagonal integral. The Fourier error for the
normalized mesh is bounded by $C_m a_N^m$ in $m>4$
higher derivatives, uniformly in the offset, since
the additional Fourier coefficients have modulus at
most one. For a general signed cell measure multiply
this bound by its total variation per volume. Periodize
after using a chart cutoff and retain the even spin
transition of the whole scalar. Take $m$ above the
fixed coefficient powers plus the desired error
power. This estimate holds with all prescribed
derivatives in unused positions, hence also in the
pairing with the completed remaining product by
[the joint test bound](source_limit.md). No separate
convergence of the numbers just estimated is required.

## Incidence identity

Take first one distinguished original field of any
top, then a list $I$ of arbitrary further original
fields. Give position $i$ multiplicity $m_i>0$,
initially one, inherited by addition. On a set $A$
write $m_A$ for their sum and use the common and
normal derivatives
$$
 D_A=\sum_{\substack{i\in A\\\mathrm{positions}}}\partial_i,\qquad
 d_i^A=\partial_i-\frac{m_i}{m_A}D_A .
$$
These formulas apply in each coordinate. Deleting
one of the $d_i^A$ gives a normal basis. This is just
a change of jet coordinates in the projection of (3)
of [the decomposition](incident_rows.md). Denote the
normal jets of a test $\Phi$ by $g_\beta$. No lattice
point is evaluated at a rounded barycenter.

Fix nested complements to the separated null planes
in the enlarged spaces. Use the common reference
changes and extend weight by weight. Average under the
signed, internal and adjoint maps of the reference.
This is possible by [the quotient identification](physical_jets.md)
and restriction of separated testing. Use point columns
in the complements. Include also a numerical output.
For each $A$ containing position 0 choose finitely many
tests giving an invertible square matrix $P$ of ordinary
reference evaluations on the possible outputs
$$
 \sum_{\substack{\beta\\\mathrm{normal\ jets}}}
       O(c_\beta;g_\beta)+
 \sum_{\substack{|\beta|\le w_A\\\mathrm{even\ scalar\ jets}}}
       n_\beta\int g_\beta(x)\,d^4x,\qquad
 \operatorname{top} c_\beta\le w_A-|\beta| .                        \tag{2}
$$
Use an empty field space below its first weight.
Indeed a dual normal monomial times a bump equal to
one near zero isolates a given jet, with arbitrary
common test supported inside the available exterior
margin. Subtract the pairing with empty exterior
times the exterior expectation to detect the fields
by definition of the null space. A test of integral
one with empty exterior then detects the number.
The reference is sufficient also for all the
component lifts by the plane equality. In the
iterated tails $P_{D_0,N}$ made with the corresponding
completed singletons and continuous scalar integrals
has inverse of norm at most $2\|P^{-1}\|$.

Extract the distinguished source once from the full
exponential. On each set $A$ containing it this gives
a pending raw field with price (2) of the decomposition,
and a pending scalar. Process in increasing set size,
collecting **all** terms on a given set first.

1. Test initially with just $A$ and a separated exterior.
   Apply the raw decomposition. To make the field outputs
   into actual singletons subtract their signed singleton
   numbers from the pending number. The row term has
   exponentially small exterior hits by (2) of
   [the equation estimate](equations.md) and (1) of
   [the central calculation](incident_rows.md), even with
   the polynomial coefficient loss. The remainder leaves
   $-H_A$ up to (1). Make the preceding scalar mesh
   replacement on the combined number and integrate the
   common total derivatives to zero.
2. Denote the resulting vector in (2) by $v_{D_0,N}$.
   Denote the tests on the original list minus the
   **completed** contributions from proper incident sets
   by $Y_{D_0,N}$. Then
   $$
    |Y_{D_0,N}-P_{D_0,N}v_{D_0,N}|
         \le C_{D_0} H_N^{-1/20}(1+|v_{D_0,N}|).                  \tag{3}
   $$
   The multiplier $K_N$ in (1) is bounded by a constant
   times $1+|v_{D_0,N}|$. The left data converge by
   induction, including at fixed sufficiently large side.
   Absorb the last term with the inverse bound at that
   side. Thus the vectors are bounded and converge, with
   final value $P^{-1}Y$. The bound obtained on these
   finite tests controls the *same* vector on every test.
3. In a larger list complete the same field as a
   distinguished insertion beside the unused labels.
   Subtract the additional exponent terms thus introduced.
   Each such term uses a nonempty further subset $B$.
   For output weight $w$, profile order $k$ and normal
   order $|\beta|$, the exponent is bounded by
   $w+k+|\beta|-4+w_B-4\le w_{A\cup B}-4$ in (2) of
   the decomposition. Numbers have the corresponding
   scalar bound. Use (1) on the whole list, retaining
   its other terms with a minus sign.
4. Apply the variation of $R_N$ to the unused product.
   For the simple gauge row the exact formula in the
   source algebra is
   $$
     \delta_2 e^S=\left(\delta_2 S
       -\frac{u\sigma}2 P B_{jk}
                         (\partial_jS)(\partial_kS)\right)e^S .
   $$
   Use the deletion matrices of (2) of [the two variations](deletions.md),
   with $P$ here the multiplier and the repeated matrix
   positions contracted in their original basis. Indeed
   $\partial_j\partial_k e^S=
   (\partial_j\partial_k S+(\partial_j S)(\partial_k S))e^S$
   for left derivatives. This includes both ordered
   splittings, and $\delta_2 S$ contains the mixed hit
   of the multiplier. The simple spin row is first order
   on $S$. The total difference gives zero. For the
   central row use the single hit (1) of
   [the raw decomposition](incident_rows.md). These
   contributions have exactly the enlarged price proved
   there. The exterior remains separated from all
   active positions.

All new pending terms consume at least one further
position. The induction is finite. In particular a
small error in one expectation has never been
multiplied by a yet unbounded projection. It proves
the insertion identity
$$
 \omega(T(F_0,F_I)(\Phi)W)
 =\sum_{\substack{J\subseteq I\\\mathrm{incident\ sets}}}
     \varepsilon_J\,
       \omega(T(C_{\{0\}\cup J},F_{I\setminus J})(\Phi)W).        \tag{4}
$$
Here $T$ denotes the original completed product, each
$C$ is (2), and $\varepsilon_J$ moves $J$ behind
position 0 in order, counting odd crossings. The
notation on the right means the differential and
integral operations on the original joint test.
For a field in the null plane minus its reference
mean the singleton output is zero, including its
number. A genuine numerical slot integrates separately.
All orders for these operations are finite by the
[distribution estimates](source_limit.md). Special
integrated central fields are included on the left
of (4), with their original continuous variable and
their actual cycle terms. The comparison to point
outputs takes place only on the right. Hence a
quadrature with a singular coinciding kernel has
not been used to identify two inputs.

## Reduction of an arbitrary word

Apply (4) successively to positions outside the
chosen representatives, in any priority order,
splitting off their representative part first.
Use the actual remaining labels in every application.
In particular a change of reference whose one-field
difference is zero is treated as a null input if its
incident prescriptions differ. The formula is linear
also on the direct sum of these presentations. A
merged field is a representative and can itself
be struck. Put numbers into the numerical slots.
For $B\subset A$ the identities
$$
 D_B-(m_B/m_A)D_A=\sum_{\substack{j\in B\\\mathrm{positions}}}d_j^A,
 \qquad d_i^B=d_i^A-(m_i/m_B)
                       \sum_{\substack{j\in B\\\mathrm{positions}}}d_j^A
$$
show that the normal orders add. For disjoint
blocks $B$ partitioning $A$,
$4+\sum_{\substack{B\\\mathrm{blocks}}}(w_B-4)=w_A$.
Hence the full merger still has (2). On a fixed
partition the paths within its blocks interleave
in exactly one order, prescribed by the next
surviving position. The signs are the shuffle signs
of their total parities. Thus
$$
 T(F_I)=T(\widehat U F_I),\qquad
 \widehat U F_I=
 \sum_{\substack{\pi\ \mathrm{of}\ I\\\mathrm{partitions}}}
      \varepsilon_\pi\prod_{\substack{A\in\pi\\
                       \mathrm{least\ member\ order}}} U_A(F_A).
                                                                    \tag{5}
$$
Here equality is in the stated pairings. Proper
partitions agree for different priorities by
induction. The full merger then agrees by detection
including the number. This proves independence of
order, graded symmetry and compatibility with
restriction, even at an intersection of diagonals.
For instance, for two nulls the full merger in
the first order contains both the direct hit of
the second null and the terms where that second
null hits an already merged field. Dropping the
latter terms would destroy the priority argument.

The coefficients were determined on the product
reference. Every step on the enlarged lists on
other returns used unprojected identities, local
lifts and winding errors, so (4),(5) have these
very coefficients there. Discrete charge and
diagram covariance follow by transforming the
reference detecting systems, using uniqueness.
On other sectors transform their frames and rank
characters together. This gives no extra discrete
symmetry of a fixed twisted expectation. On
independent simple copies the mixed mergers of
an equation with only spectators in other copies
vanish, since in the reference the untouched
exponents factor by [the product rule](joint_columns.md)
and detection is available there.
