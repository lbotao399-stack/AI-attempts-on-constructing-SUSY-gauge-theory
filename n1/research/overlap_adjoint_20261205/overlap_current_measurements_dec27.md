# Original gauge variation with measured fermions and coincident fields through weight four

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E10.2, E08.2 and E12.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 27 December 2026 UTC.
Input **4389351951c3d0d7d885a6ddcad02f286ae80fcb**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**,
Proposition 118.6 and Lemma 118.7, pp. 954–955, for the
shared substitutions. Assume the estimates of §§7–16 and
118–120 used in the cited adjoint inputs. Use the selected
massless four-axis antiperiodic SU(2) adjoint Majorana
half-overlap, periodic fundamental links, angle zero,
trivial imposed center, original vacuum and all saturations.
Take the cutoff limit at fixed selected period first.

* [Current (1)–(5)](overlap_marginal_current_dec27.md)
  **ded8854379930864d38f6ac3f2b21acf75ce1a54**.
* [Gauge (1)–(7)](overlap_marginal_gauge_dec27.md)
  **ec581b658b70975412b0f395bc928f2358c1d897**.
* [Incidence (1)–(5)](overlap_variation_incidence_dec27.md)
  **02ede945f88b2757c5fedf9d1f0454448adda994**.
* [Equations (1)–(5), (16)–(17)](overlap_schedule_field_equations_dec26.md)
  **674823e519b703f01a1f50f78ac91f3258a65b38**.
* [Null (14)–(22)](overlap_schedule_null_operators_dec26.md)
  **bd745e458279910f444eaa5ad59139a968b680b9**.
* [Calibration §1](overlap_variation_calibration_dec27.md)
  **360329061f0690f8a7c174d59eeab8ac0d6a1a01**.
* [Weak graph (1)–(5)](overlap_variation_graph_dec27.md)
  **ae47b6bfaefde288240025c3576c762f8f9ab318**.
* [Deletions (1)–(4)](overlap_composite_contacts_dec25.md)
  **02e29204efe6f5ff3735143eb36d3046fb870056**.
* [Breaking (1)–(2), Lemma 1, (9), (12)](overlap_schedule_breaking_dec26.md)
  **0992360b2935d173f30409d694a615f25f76e188**.
* [Columns §§1–3](overlap_schedule_columns_dec26.md)
  **0af3494e8e99bbc22130965f8848da43fbe0af50**.
* [Products (2)–(12)](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Transport (1)–(5)](overlap_microscopic_marks_transport_dec26.md)
  **286cb32a18c186b232083936c10b49cb99eee797**.
* [Zero (1)–(6)](overlap_variation_zero_dec27.md)
  **c9fda7d43d537854df5cdb593d15ebebfc653c5a**.
* [Spin (1)–(4), §4](overlap_variation_spin_dec27.md)
  **be65098bb0d708f185babdffaf05aed11c0ffb77**.
* [Hits (1)–(7)](overlap_marginal_hits_dec27.md)
  **040b0ea1ceb9c61557941c00b36f3505e49a0d6d**.
* [Curvature (1)–(8)](overlap_passive_curvature_dec27.md)
  **7ce1679bad01e2211930aac400b32fdef6694718**.

## 1. Statement

Use the full centered output at level $s$, its common history
and the stabilized shared graph at a fixed selected period $d$.
Take either output chirality of the **whole** current row $R_N$
of Current (1). Write $M=M_{0,N}=a_0/a_N$. Let $I$ be any
fixed list of physical field coordinates of dimensions $3,7/2,4$
with the completed products and numerical terms of Current.
Use smooth joint profiles $h(x_0,(x_i)_{i\in I})$ with their
spin transitions. All coincidences are allowed. A derivative
put on a lower field's profile is part of that test, as in
Hits. Write $h_J$ for restriction to $x_i=x_0$ for $i\in J$.
Set
$$
 \begin{split}
  \lambda(J)&=\sum_{i\in J}(4-\Delta_i),\\
  \mathcal A&=\{J\subseteq I:\lambda(J)=0\},\qquad
  \mathcal B=\{J\subseteq I:\lambda(J)=1/2\}.
 \end{split}                                                        \tag{1}
$$
Thus $\varnothing\in\mathcal A$. A member of $\mathcal B$
has precisely one curvature–gluino coordinate and any
number of weight-four fields.

Use the following three operations on the measured word.
Every operation is paired with the unchanged physical product
on the complement and the original common vacuum division.

* $\mathcal L_N(J)$ is the weak link part of the row for
  $J$ in Current (2), with $\beta=0$. Include its actual
  coefficients. For $J=\varnothing$ this is $Z_Nq_N$ times
  Gauge (2), now acting on the **whole** conditional pullback
  $u_Y$, including the measured fermion columns. Weak graph
  (1) defines it on arbitrary bounded Borel coefficient tests.
* $\mathcal F_N(c)$ replaces a measured letter by a clover.
  More precisely put the compact occurrence $C_N c$ of
  Curvature (1) at $x_0$, summed over microscopic sites,
  with the external covector propagated by the same auxiliary
  path as the removed letter. Thus this is a sum over measured
  positions with the clover divided by $t_N$, the numerical
  tensor $c$ acting on the two-form and spin indices, and the
  original adjoint color pairing. The remainder of the
  measured word is centered.
* $\mathcal S_N(m)$ is Spin (1) with $t=N$, namely a
  replacement at each measured position by the original column
  times the site spin matrix $m$ acting on the centered letter.
  Its test includes the value at the replacement site.

In the last two definitions use the sign of **left** deletion
and the passive order specified below. In particular, in the
last operation the odd replacement must again be moved to the
deleted position. In all sums use the coefficient of the
ordered source monomial of Incidence. This fixes the signs
also for odd physical labels.

**Claim.** There exist numerical tensors $c_N(J)$ for
$J\in\mathcal A$ and $m_N(J)$ for $J\in\mathcal B$,
depending only on the indicated labels, row, period and
cutoff, with
$$
       |c_N(J)|\le C_{\epsilon,d,J} M^{1/2+\epsilon},
       \qquad |m_N(J)|\le C_{\epsilon,d,J} M^\epsilon
                    \quad(\epsilon>0),                            \tag{2}
$$
such that the following measure has a limit in total variation:
$$
 \boxed{\displaystyle
   \sum_{J\in\mathcal A}\!\pm
     (\mathcal L_N(J)+\mathcal F_N(c_N(J));I\setminus J)(h_J)
    +\sum_{J\in\mathcal B}\!\pm
     (\mathcal S_N(m_N(J));I\setminus J)(h_J).}                     \tag{3}
$$
Its difference from Current (2) is bounded in that norm by
$C_{d,s,I,h} M^{-1/3}$. The bound uses only fixed smooth
seminorms. For $h=f\otimes\Phi$ its subsequent period limit
on local reads is $(\mathfrak D_{V,f}Z[\eta;Y])_I(\Phi)$
of Incidence (4). The same kernel acts on joint tests.
There is **no explicit double fermion deletion** in (3).
The weak derivative still acts on the whole conditional law.

In particular with no weight-four coordinates there is just
one weak link operation, one curvature coefficient independent
of the field list, and at most one spin replacement coefficient
per individual $7/2$ field. In §5 we give a case with measured
fermions where the original gauge operation itself has a
limit and $q_N$ can be dropped. In general (3) controls a sum.
It does not give separate bounds on the three measures or a
limit of the numerical tensors.

## 2. The actual microscopic births

The secondary rows of Current (2) require
$9/2-\lambda(J)-|\beta|\ge4$. This gives exactly (1) and
$\beta=0$. At $9/2$ only the odd parity of Equations (1)
occurs. Apart from summations by parts, the gluino equation
has an adjoint multiplier of weight two, hence a curvature,
and the gauge equation one of weight $3/2$, hence a gluino.
Indeed a color vector of weight zero or one is absent, and
no lower odd row permits a derivative. At four use Calibration
§1. There are only summations by parts and a gluino equation
with a one-gluino multiplier. The former give zero identically.
For a row with consumed set $J$ its numerical coefficients
including the fixed reference factors are bounded by
$C_\epsilon M^{1/2-\lambda(J)+\epsilon}$ by Null (15), (21)
and the boundedness of its complementary coordinates. For the
empty set use Breaking (9), (12). No boundedness of the
secondary *null coordinate itself* is used.

Keep the even physical exponential $T=\exp(\mathsf d+S)$
at the microscopic start. In the first line of Incidence (1)
the term on the measurement from an equation with gluino
multiplier $X_i$ in the gauge row, after the weak link term,
is the following expression in operator order, before its
overall $-g^2/(2h_Nt_N)$ and spin and row factors:
$$
  -X_i(\dot D X)_l T\,\partial_l u_Y
  -B_{il}T\,\partial_l u_Y
  +X_i B_{lm}(\partial_l S) T\,\partial_m u_Y
  +\tfrac12 X_iB_{lm}T\,\partial_l\partial_m u_Y .                  \tag{4}
$$
Here $B=\dot D C^{-1}$ is skew. This is Deletions (4)
and Incidence (2), with $\partial_l T=(\partial_l S)T$.
The third term has coefficient **one**. In particular it
occurs even for a word with a single measured letter.
The gluino equation contributes just the first line of
Equations (16) with $T\,\partial_j u_Y$ in place of
$\partial_j E$. Keep the factor $(-1)^{|\mathsf P|}$
there, the signs of (4), and the conversion of Equations §2
on each word. The original rows in this argument have their
trace and internal one-letter terms.

Here is a precise way to compute the passive signs. At fixed
links and shared draws generate measured words by an even
exponential of the stacked row $B_s X$ with odd sources.
Use the source on the **right** of each letter so that
$\partial_l$ of its exponent gives $(B_s^T\zeta)_l$.
Extract the coefficients with the corresponding word-order
permutation, or equivalently differentiate the ordered measured
word before introducing the sources. For $\partial_l\partial_m$
the factor in front of the exponential is
$(B_s^T\zeta)_l(B_s^T\zeta)_m$ by the graded rule. Give just
these factors and the single factors produced by a deletion
the new name $\zeta'$. Move odd variables with their signs.
Use the same order to define the compact sources of §1.
For instance writing a product of an odd ordinary replacement
and a passive variable as $\zeta'{}^T m X$ requires one
interchange. The conversion back in $\mathcal S_N$ uses the
same interchange. At the end identify $\zeta'$ with $\zeta$.
At no point is the passive variable an occupied end. This
is Transport §1 applied to a derivative, with **no** self
half form inserted for these centered variables. It works
for repeated coordinates and for each saturated coefficient
before dividing by the unmarked vacuum.

Use a tag linear in the row on every term of (4) and its
gluino counterpart. In the third term, if a nonempty
coefficient of $\partial_l S$ is used, include its labels
in the consumed set. For the others the consumed set is that
of the row. The remaining factor $T$ always has its full
complementary labels. After the tag has been fixed the
calculation is linear in the additional occurrence. In
particular products of two marked occurrences carrying the
tag cannot be formed.

The raw per-root cost of a birth with consumed set $J$ is
$$
                 C_{\epsilon,d,J} M^{1/2-\lambda(J)+\epsilon}.
                                                                    \tag{5}
$$
For the extra labels of $\partial_l S$ use Products (6)
at level $N$ on their connected nonscalar coefficient.
Differentiating one exposed letter removes one slot and
costs the fixed number of choices and the slot units. The
site of that slot is joined to the chain at its end, so
there is no unrestricted second site sum. Each starting
counterterm is on the full diagonal with a fixed stencil.
For a chain through the varied link, sum the two sides of
that link with the block estimate of Breaking, Lemma 1,
including the two moments and the fixed number of derivatives.
A shift of a profile or of its diagonal derivatives to the
stencil root costs a polynomial in chain length by Null
(14a). The exponential pays for this polynomial and the
cover. Finite powers of $h_N,t_N$ and their inverses and
the fixed-ratio costs here are subpowers of $M$ by Step and
Breaking. Failed raw tests keep their actual flag as in
Breaking. These bounds give (5) with the profile supremum
inside the sums. The support of a passive end is included.
All new tensors are color singlets with these ends present.

## 3. One curvature coefficient for each set of weight-four labels

First follow the tag with two passive slots. Its linear
steps cost at most $C_jL^{-1}$ including the children by
Transport (2). A hit adds one or more nonempty physical parts
on disjoint labels. At an input level $l$ their cost together
is at most
$$
              C_\epsilon M_{0,l}^{-\lambda(K)+\epsilon}             \tag{6}
$$
for their union $K$ by Products (6). Use Transport (3) and
Hybrid (2) for the fixed power of a scale polynomial at a hit.
On a complete line of descent there are at most $|I|$ hits.
The omitted ratios at these steps, all the hit polynomials,
the number of placements of the hits among the levels and
the pre-ratio constants along the remaining intervals together
cost at most $C_{\epsilon,I}M^\epsilon$ for every $\epsilon>0$,
exactly as in Hits §3. Thus (5) gives a terminal cost
$C_{\epsilon,s,d,I}M^{-1/2+\epsilon}$. The tag is never
extracted as a scalar. This controls the last term of (4)
without any condition on two measured positions.

Now follow one passive slot. With consumed set $J$ the
ordinary parity is even for $J\in\mathcal A$ and odd for
$J\in\mathcal B$. These are parities after stripping the
physical sources. Choose $r$ once for the single curvature column and the
spin reading, independently of the list. Use the fixed-order
constants of Transport §§2–3 at the finitely many lower steps
whose index does not yet include the given list. No growing
order of derivatives is needed for the two leading readings.
First work on $\mathcal A$ in order of
increasing cardinality. Use the following exact recursion.

1. At $N$ take the signed sum of the births (5) on $J$.
   Below $N$, at $l-1$ take the connected terms containing
   the **residual** tagged entry on $U\subsetneq J$ at $l$
   and ordinary parts on a partition of $J\setminus U$.
   Use all placements and multiplicities of the actual step.
   These terms are the forcings $H_{l-1}$ of Curvature (5).
   The linear step without new labels is excluded.
2. Apply Curvature (6) with those forcings down to the same
   fixed $r$. Call its tensor $c_N(J)$. Subtract $C_N c_N(J)$
   on $h_J$ at the microscopic start on this label set alone,
   and use the actual resulting entry (7) of Curvature as the
   residual on $J$.

The forcings are already known in step 1. In fact every
proper subset in this recursion belongs to $\mathcal A$.
Inductively its residual has bound
$$
            C_\epsilon M^{1/2+\epsilon}M_{l,N}^{-3/2}.              \tag{7}
$$
At a hit (6) has $\lambda(K)=0$. The loss $L_l^{3/2}$
for the missing linear step and the hit polynomial are
subpowers of $M$. The induction is finite, so for any
prescribed final $\epsilon$ use smaller ones on the proper
subsets. This gives precisely Curvature (5). The output of
step 2 has (7) and the first bound of (2). Joint tests remain
on the entry throughout this operation. Contraction to $h_J$
is the diagonal map of Curvature §2.

For an observation above $r$ use (7) for all entries down
to $s$. The computation of $c_N(J)$ still uses $r$, including
the terms below $s$. For $s<r$ the finitely many steps below
$r$ use the ordinary bounds with no further subtractions.
In particular (7) at any fixed level is $O(M^{-1+\epsilon})$.
Additional hits at the fixed lower steps preserve that bound.

The positive occurrences removed in step 2 act with the
**full** exponential on the complement at $N$. Indeed work
at the input with one tag. Subtracting these occurrences
from its linear coefficient and propagating the difference
is an exact identity, also in all larger source coefficients.
The connected propagation of this difference is just steps
1 and 2 by disjointness of source labels. This explains why
the residual, including the backward sum of Curvature (7),
must be used for subsequent hits. All later contacts of a
positive occurrence with the other fields are already in
$\mathcal F_N$ in (3). They must not be added again.

## 4. The spin coefficients and the error

Enter $\mathcal B$ at birth or on the first hit acquiring a
label of dimension $7/2$. In the latter case (6)–(7) give
$$
         M^{1/2} M_{l,N}^{-3/2} M_{0,l}^{-1/2}
                                  =M_{l,N}^{-1} .                  \tag{8}
$$
All estimates in this paragraph allow a factor
$C_\epsilon M^\epsilon$. Every later hit staying in
$\mathcal B$ adds only weight-four labels.

On each such entry at level $l$ apply the spin reading
$\eta$ of Zero (1) to the constant profile on the short
lift. Take out the positive raw letter of that reading on
the common diagonal $h_J$ at this root, leaving the old
entry minus that raw letter on the two signed lists of
Hits (2). Write $m_{l,N}(J)$ for the matrix so obtained,
in the replacement order of §2. Thus after bringing the
combined tags to their prescribed place, a literal
$\zeta'{}^T\eta X$ in the left-source convention corresponds
to $m=-\eta$ for the ordinary replacement with the source
on the right. The incoming entry includes
all the sources from (8), the linear continuation of the
preceding difference and the hits of those differences with
further weight-four parts. The diagonal profile has two
spin transitions, so is periodic in its common position.
All other data used for the reading translate with the
parent. This gives a numerical matrix, common to the roots.
The signed split is a linear operation before any further
hit. It uses the intermediate raw receiver of Hybrid.

In the divided units of Zero, both the matrix and the
residual on $J$ have bound
$$
        C_{\epsilon,d,J} M^\epsilon M_{l,N}^{-1}.                   \tag{9}
$$
Indeed on the signed difference Zero (2) gives $C_j/L$
after summing the children. For a joint profile expand
to degree zero at the incoming root. The test remainder
costs $C_j(1+n)4/L$ in incoming norm by Columns §3
and then uses just the first line of Zero (2). This
argument is on the **whole** profiled array, so an entry
born with the two odd positions at different sites is
covered. Long supports and changes of lifts retain the
estimates of Zero §2. The raw site map on the diagonal
has a bounded scaled profile norm. Use (8), (5) and the
same finite hit count with (6) and a missing ratio $L_l$
at each hit. The placements of the first forcing and the
linear pre-ratio products cost arbitrary subpowers as
before. Division and restoration of the $h$ factor have
the costs of Hits §3. This proves (9). Stop the numerical
splitting at $r$, including $r$ itself, choosing that
fixed lower level in the eligible range for both readings.

As in Hits §5 the positive raw letter acts on the entire
incoming ket on the complementary labels. After the
exterior identifications its measure is Spin (1) at $t=l$,
with matrix $m_{l,N}(J)$ on the test $h_J$. Moving the
consumed odd source to the tagged position first implements
the sign in (3). Its negative copy has all further hits in
the residual recursion. By Spin (3) the cost of changing
the positive occurrence from $l\ge s$ to $N$ is bounded
by $C_{s,d,I}|m_{l,N}(J)| M_{0,l}^{-3/4}$, for fixed
test bounds. The same estimate follows for joint profiles
by expanding on the product torus in the spin frames,
summing the separate smooth bounds with sufficiently many
derivatives. Put
$$
                   m_N(J)=\sum_{l=r}^N m_{l,N}(J).                 \tag{10}
$$
The omitted terms with $l<s$ have size $O_{s,d}(M^{-1+\epsilon})$
by (9) and multiply the uniformly bounded original spin
operation of Spin §1. The replacement errors sum to at most
$C_{\epsilon,s,d,I}M^{-3/4+\epsilon}$ since
$M_{l,N}^{-1}M_{0,l}^{-3/4}=M^{-3/4}M_{l,N}^{-1/4}$.
This proves the second bound in (2) without choosing an
observation-dependent matrix.

For all other one-passive terms stop the improvement at
the first entry with $\lambda(J)\ge1$. At birth (5)
already gives $M^{-1/2}$ up to subpowers. From (7) and
(9) the two possible first hits give, respectively,
$$
  M^{1/2}M_{l,N}^{-3/2}M_{0,l}^{-1}
       =M^{-1/2}M_{l,N}^{-1/2},\qquad
  M_{l,N}^{-1}M_{0,l}^{-1/2}
       =M^{-1/2}M_{l,N}^{-1/2}.                                    \tag{11}
$$
Further linear steps use Transport (2) at $L^{-4}$ before
the children regardless of parity. Further hits obey (6).
This leaves a bound $C_\epsilon M^{-1/2+\epsilon}$ at
the fixed observation. The residuals in (7), (9) have at
least this decay there.

Restore the terms at $s$ by Spin §4 with the finite
exterior norm. There is exactly one tagged factor in
each coefficient, whether it has one or two passive ends.
All complementary nonscalar factors are bounded there
by Products (6). Use the **combined** numerical terms of
Products and Translations before estimating the coefficient.
No bound on an isolated growing scalar subtraction is
required. This gives the claimed $M^{-1/3}$ error after
allowing the subpowers. To restore the graph apply Weak
graph (2) first to the original link and deletion terms
and separately to the microscopic clover and site
replacements. The latter are finite stencils with endpoint
covariance, the actual measured columns and polynomial
cost by (2), so the same proof there applies. Choosing the
power after those costs pays for the change. This step
uses no pointwise differentiation of a Borel function.
Current (2) and Incidence (4) now give (3) in both stated
limits.

## 5. A separate gauge limit on a fermionic measurement

Use only dimension-three physical fields and plus output,
and take every measured auxiliary letter in the minus spin
space. The Borel coefficient on the gauge history and graph
is still arbitrary. Here $\mathcal A=\{\varnothing\}$
and $\mathcal B$ is empty. In the calculation of the
empty-set tensor restrict the passive variable to minus
spin. This restriction commutes with every passive column,
which acts by the identity on spin with the seam sign.

To see why the curvature tensor vanishes, lift the proper
axis inversion $x\mapsto-x$ by the chirality matrix. It
acts with opposite signs on the two spin spaces, also on
their duals. Both original equations transform as the
output spinor. For the first, the clover has two vector
indices and the overlap is covariant. For the second,
the gamma vector and the sum of transported link derivatives
both change sign in the contracted index. The constant
skew pairing is preserved. Left deletion transforms in
the dual slot, so (4) and the gluino contact with no
consumed physical labels intertwine this same action.
One can check the transformation before introducing the
passive copy by applying the substitution to the measured
generating exponential. Leaving a single minus covector
free retains its minus spin action.

The argument concerns the **unmeasured coefficient**.
The marked placements, unmarked integration, compact
clover and constant readings use the signed permutations
of Columns §1 and Breaking §1. In particular at a parent
inversion permutes the complete child sum. It need not
fix an individual displaced kernel. The affine two-form
in (1) of Curvature is even. Hence an equivariant reading
on that two-form and a minus covector with plus output is
its own negative. This holds initially and after each
linear step, since there are no proper subsets forcing
the empty set. All $b_i$ in Curvature (6) vanish, and
$c_N(\varnothing)$ restricted to these measured slots is
zero. It is unnecessary to rotate the Borel test or to
assume a separate chiral symmetry of a fixed gauge field.

In this case (3) consists exactly of $Z_N q_N$ times
the weak derivative in Gauge (2) on the measured word.
Boundedness of (3) in total variation and $q_N\to1$
allow the replacement by $Z_N$ as in Gauge (6).
Thus Gauge (7) holds for these **fermionic** measurements
at arbitrary coincidence with the bilinears. Reflecting
the spin spaces gives the other output. For a general
list through four, one may instead divide the **entire**
expression (3) by $q_N$, keeping the same limit. Dropping
it on the link operation alone in that generality is not
justified by the estimate.

This calculation neither treats raw elementary slots as
centered nor asserts an unrestricted separate gauge
variation for fields of larger dimensions. It supplies
a form of the original measured current identity under
the stated construction hypotheses. No grade is assigned.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
