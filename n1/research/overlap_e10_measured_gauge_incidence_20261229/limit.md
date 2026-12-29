# Returning to the common physical product

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap E10.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/6929abb4da4672ed88fa1f91d3b05a13fc100805).

## 1. Statement

Use [Setting](setting.md) and the prescription of
[Columns](columns.md) and [Contacts](contacts.md).
Let $V_{i,N}\to V_i^{(d)}\to V_i$ in each of the
additional slots, in the order of limits there.
Use $\mathcal L$ for all the older slots,
with the columns of
[Several (4)](../overlap_adjoint_20261205/overlap_several_equations_dec29.md),
[Gluino (6)](../overlap_adjoint_20261205/overlap_gluino_equations_dec29.md)
and [All (5)](../overlap_adjoint_20261205/overlap_all_equations_dec29.md)
as appropriate. At fixed selected period use
their fixed-period versions. Work in the
hypotheses of these results.

**Theorem.** On evaluating the exterior
output on the prescribed physical arguments
and integrating the auxiliary draws, the
completed product at $N$ converges in total
variation on the fixed measured graph $W_0$
to
$$
 \boxed{\displaystyle
     \operatorname{sgn}\ \mathfrak m_K\otimes
       T\big((O(V_i;f_i))_i,\mathcal L,I\big).}                    \tag{1}
$$
Use first the cutoff limit at fixed period
and then the period limit on the local tests.
Tensor notation includes pairing with joint
smooth profiles. The sign restores the
requested order. The lists are finite, with
no bound on the fixed weights of the extra
equations or of the physical fields. Use the
same graph for every measured argument, with
one value for each repeated variable.

For a slot centered by its actual one-point
number throughout, replace its field in (1)
by this field minus its mean. In particular
if the support of such a centered slot has
a positive distance to all other physical
arguments, (1) is zero. It may meet all
measured arguments. One can omit all the
contacts specified by
[Compression §4](compression.md) in (1).
On the forest class there the **original**
rule with the unpaired-site cut works at
every fixed weight, with no additional
measured gauge term.

## 2. Separated terms

Fix the resolutions, $d$ and $t$. First use
the full rule. Expand the surviving new
slots by Setting (1). Keep the summation by
parts on the whole test. A term containing
at least one literal new gauge row, with
its matching incidences, costs
$C_{m,t}M^{-m}$ in variation for every $m$
by [Separation (2)](separation.md). This
estimate is on the completed term. It
allows other new literal slots as well as
each of the old microscopic rows including
each breaking generator. A summation by
parts identity contributes zero before
an estimate. With no such gauge component
left, a literal new gluino equation costs
$C_{m,t}M^{-m}$ by Gluino, Lemma 2. Its
proof uses each elementary hit and each
other microscopic row only through the
site separation or a connecting kernel
and its absolute polynomial cost. It works
on the individual type-one stencil terms
with polynomial coefficients here, exactly
as in All, Step 1. This order avoids
differentiating the gluino estimate.

The remaining new positions are either
consumed physical labels at $t$ or the
numbers $\mathsf n_N$ of Setting (1) in
the surviving slots. Even for joint tests
the latter are bounded on fixed smooth
profile norms, by
[Every weight (2)](../overlap_adjoint_20261205/overlap_equations_every_weight_dec29.md)
and the one-label bounds used in Gluino,
Step 1. Repeated use on different variables
costs a fixed increase in differentiability.
Indeed on product tests the bound is the
product of the single-variable bounds, and
on a box the Fourier expansion converges
with these weights after a fixed number
of additional derivatives. Use the
separated boxes of Setting §3.

This reasoning still applies to the
unpaired terms. Their numerical labels
act on the tests **including** $G_A$.
All derivatives of that mask used here
are bounded at fixed resolutions, uniformly
in the sites in $A$ and in $N$. One can
keep the mask until the unpaired estimate,
or use the same Fourier argument also in
the unpaired sites in physical units.
The factor for each unpaired site ranges
over a translate of the same smooth cutoff
on the period, and the number of such
sites is bounded by the elementary list.
The masks for the remaining microscopic
positions still enforce all the old gaps.
There is no mask left from the new slots
on the scalar-pair terms.

Now carry out Steps 1–3 of All and
Several on the other slots. Any old
literal gluino or growing calibrated row
removed in their first step is put back
in their unmeasured expression as there.
Only their own measured comparison is
used. In its main term $\mathfrak m_N$
factors off and the surviving new numbers
act on the unmeasured tests. Terms with
an unpaired column have the $C_t a^{1/4}$
bound just described. The other measured
error is $C_t e^{-cy^{1/40}}$.
Use the old brackets, the change of starts
and the old restorations as in those steps
and Gluino, Step 3. The consumed new labels
enter as ordinary fixed-weight physical
arguments. For the change of starts of
[Hybrid (1)](../overlap_adjoint_20261205/overlap_original_current_hybrid_dec27.md)
the surviving new numbers use the
one-label bounds at fixed $d$, independent
of $t$, on tests with the earlier
resolutions fixed. At this point there
are no unpaired-site factors. Thus there
is no new $t$ dependence in the coefficient
of $M_{s,t-1}^{-1/20}$ in Several (8).

## 3. Restoring a number at a time

It remains to replace the numbers in
the **unmeasured** product with all
starts at $N$. For a product $Y$ of the
other physical fields, including the
ones already restored, at the positive
gaps use
[Output (1)](../overlap_adjoint_20261205/overlap_variation_output_dec27.md)
with the scalar physical evaluation. There
are no incident sublists for this position.
In the notation of Gluino (7) this gives
$$
 \begin{aligned}
  \omega_{d,N}(O_N(V_{i,N};\Phi)\,Y)
    &=\mathsf n_N(V_{i,N};\Phi)\,\omega_{d,N}(Y)\\
    &\quad+\omega_{d,N}(R^{V_{i,N}}(\Phi)\,Y)
                    +O(C_t a^{1/20}).                              \tag{2}
 \end{aligned}
$$
There is no extra observable on the history
in (2). For the gauge part the middle term
is $O(C_{m,t}M^{-m})$ by the unmeasured
case of Separation. A physical field at
$N$ uses the same bounded stencils and
polynomial coefficients there. For the
gluino part use the unmeasured case of
Gluino, Lemma 2. For a difference use the
identity. In particular the large-weight
estimate is needed only on the **literal**
summand of (2), once per slot, and no
large stencil coefficient multiplies
the error in (2). Extend (2) to joint
tests by the separated expansions of §2.

This restores precisely the ordinary
operation of
[Prescription §§2–4](../overlap_adjoint_20261205/overlap_original_current_prescription_dec27.md)
on the physical columns of (1), with
the discrete measured factor. The error
at fixed resolutions is bounded by
$$
 C_{m,t}\big(M^{-m}+a^{1/20}+a^{1/4}
       +M_{t,N}^{-1/20}+e^{-cy^{1/40}}\big)
                  +C M_{s,t-1}^{-1/20}.                          \tag{3}
$$
The period, earlier levels and lists are
implicit. The last $C$ is independent
of $t$ and $N$. Terms omitted by Compression
cost at most the first type of error
in (3), for the full prescribed sum of
placements. An unchanged literal on that
class can equivalently use the last
argument of Compression §4.

## 4. Limits and compatibility

Let $N$ increase with $t$ going to infinity
slowly as in Several, Step 4. After (3) all
coefficients are those of physical labels of
fixed weights in the fixed finite-dimensional
spaces of [Equations](../overlap_adjoint_20261205/overlap_schedule_field_equations_dec26.md).
The derivative coordinates have the specified
order inside the earlier family, so
[Batches §1](../overlap_adjoint_20261205/overlap_dimension_four_batches_dec27.md)
applies. Remove replacements and events from
the inside by Prescription (5)–(6). Pass
to the fixed graph, then to the local
period limit, as in Several, Step 4.
This proves (1). The same countable
selection and the bounds on fixed bases
suffice. Equations (15) gives the limiting
spaces and all their vectors. No new
sequence of couplings is selected.

Apply the statement also on restrictions
of the list and use multilinearity with
the one-point numbers. This proves the
centered version and the separated
assertion by Every weight, Theorem 1(c).
For general coincidences the physical
contacts are those of
[Null operators (4)](../overlap_adjoint_20261205/overlap_schedule_null_operators_dec26.md)
on the second factor, with no auxiliary
test here. They do not act on $\mathfrak m_K$.

In the full rule Several, Lemma 4(b),
is still an exact equality. In the slot
being compared the physical column identity
and the residual identity hold before the
other slots are evaluated. For every chosen
subset of new gauge positions the same
replacements are made on both sides, with
the same differentiated **measured**
coefficient. For smooth measurements this
is linear in the common equality. The
transpose extends it to Borel measurements.
One may use the same cuts for omissions on
both sides or use the exact rule first.

The assertions concern completed products
and the specified omissions. They do not
give separate limits for all removed
contacts, arbitrary exterior evaluations
on the final measured diagonals, or control
at growing weight. No change in grade is
claimed.
