# An explicit contact on the measured links

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap E10.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/6929abb4da4672ed88fa1f91d3b05a13fc100805).

Use [Setting](setting.md) and [Columns](columns.md).
This note specifies the additional terms of the
prescription. They are used only on a surviving
higher gauge component. In particular the lower
calibrated slots keep their previous meaning.

## 1. One elementary motion of a gauge row

At one final assignment, expand the coefficients
of [Every weight (1)](../overlap_adjoint_20261205/overlap_equations_every_weight_dec29.md)
and the transported differences. Use the original
color sum in [Equations (3)–(4), (16)](../overlap_adjoint_20261205/overlap_schedule_field_equations_dec26.md).
Let $i$ be one such term and let $\mathcal X_i$
denote the two added link derivatives of
[Both deletions §2](../overlap_adjoint_20261205/overlap_composite_contacts_dec25.md)
in the chosen color component. It includes the
transport on the incoming bond. It has zero
Haar divergence. Suppress color indices and write
$$
 \lambda=g^2/2,\quad c_i=h^{-k_i}t_N^{-n_i},\quad
 D_i=\mathcal X_i D,\qquad H_i=D_i C^{-1}.
$$
The letters of an adjoint stencil $P_i$ are
centered. Include in $P_i$ the transport back
from the variation site of the shifted force.
With the common test, normalizing coefficients
$a_r^4\alpha$ and difference signs outside, the
two possible factors at the original slot are
$$
 \begin{aligned}
 R_i={}&c_i\Big\{\big[E_i+
   \lambda(-\tfrac12X^TC D_i X+\tfrac12\operatorname{Tr}D_i)\big]P_i\\
 &\qquad+\lambda\big(\mathcal X_i P_i-
     (D_i X)_l\partial_lP_i+
                 \tfrac12(H_i)_{lm}\partial_l\partial_mP_i\big)\Big\},
 \qquad
 T_i=+\lambda c_i P_i .                                            \tag{1}
 \end{aligned}
$$
The $\partial_l$ are **left** odd derivatives.
Use the fixed convention for the force $E_i$
in an integral with its weight. As in
[Startup §§1–3](../overlap_adjoint_20261205/overlap_breaking_multiple_start_dec28.md)
keep one gauge weight on each face. In particular
the differentiated force contribution is defined
at a collar zero without division there. The
derivative of the transport in $\mathcal X_i P_i$
is included. A common summand with its difference
sign multiplies both $R_i$ and $T_i$ once.

Here is the reason for the positive sign. If $B$
is an even fine link function and $E$ a remaining
centered word with link coefficients, at first
smooth in the varied links, Equations (16)–(17)
gives
$$
 \begin{aligned}
 \omega(R_i E B)+\omega(T_i E\,\mathcal X_i B)
      &=\omega\big((\delta_i E) B\big),\\
 \delta_i E&=-\lambda c_i\big[
      P_i\mathcal X_i E-P_i(D_i X)_l\partial_l E\\
 &\hspace{28mm}
      +(-1)^{|P_i|}(H_i)_{lm}\partial_l P_i\,\partial_m E
         +\tfrac12P_i(H_i)_{lm}\partial_l\partial_m E\big].
                                                                    \tag{2}
 \end{aligned}
$$
Here $|P_i|$ is the number of letters modulo two.
We write $\omega$ for the actual normalized original
integral, extending it linearly to include the
simultaneous conditional substitution in Columns.
Identity (2) uses the derivative on $B$ just once
and does not move a derivative onto a logarithm
of a probability. It is an identity **after**
integration. The force acts on the original
weighted coefficient. All terms in $\delta_i E$
are retained, including the mixed deletion on
$P_i$ and $E$. No single-site replacement of the
overlap by its first continuum term is used.

## 2. Simultaneous contacts

Let $H$ be the set of surviving new literal
gauge components of the final term. These
components have the gaps of Setting §3. Expand
the shifted force positions first. Distinct $i$
in $H$ have disjoint bond neighborhoods and their
$\mathcal X_i$ commute. The directions, including
the transport of motion $i$, are unchanged by
the other selected motions.

For every $S\subseteq H$ replace $R_i$ by $T_i$
for $i\in S$, leaving their original positions
in the word. Apply the measured expansion of
Columns to this list. On its scalar measured
coefficient $B$ use
$$
                       \mathcal X_S B=\prod_{i\in S}\mathcal X_i B   \tag{3}
$$
where the product means **composition acting on
one $B$**. Thus for two slots it is
$\mathcal X_i(\mathcal X_j B)$. Take this one
term with its original coefficient, masks, test,
conditional product, and its original signs.
Denote the resulting integrated term including
the sums of its measured assignments by $I_S$.
Use
$$
             \boxed{\mathcal I_H=\sum_{S\subseteq H} I_S .}          \tag{4}
$$
When $S=\varnothing$ this is the unchanged term
containing every literal row. The others are the
additional contacts. Each has a coefficient
given by (1), one motion per marked slot. In
particular, for $H=\{i,j\}$ with both slots first
and no direct hits, the new integrand beside
$R_iR_j E B$ is
$$
  T_i R_j E\,\mathcal X_i B+
  R_i T_j E\,\mathcal X_j B+
  T_i T_j E\,\mathcal X_i\mathcal X_j B .                           \tag{5}
$$
There is no $1/2$ on the last term. The motions
are even. The parities of $T_i,R_i$ agree.
Moving $R_i$ to the front to apply (2) gives
precisely the same permutation sign as moving
$T_i$ to the front. The same statement applies
to the positioning of sources and the conversion
to field order on the whole polynomial, since
(2) is first used in the single operator order.
If some measured label contracts directly into
a microscopic stencil, use exactly the word and
sign from Columns before making such a move.

For smooth measured functions, expand (3) by
the product rule. Each $i\in S$ hits a factor
depending on a varied bond. For a positive
passage in a path use the insertion at that
bond, and for an inverse use
$X(U^{-1})=-U^{-1}(XU)U^{-1}$. Sum over all
occurrences, also when two motions hit one
factor. A force difference uses its whole
fixed stencil and the variation site of that
summand. In particular (3) gives zero in a
term in which one of these motions misses
all active measured factors.

This is a prescription at marked incidences.
One can retain each assignment of motions to
smooth factors separately before summing.
Its coefficient uses only the originating
row and the hit measured factors with their
sites, shared pair data and paths. It does
not use the readings on any spectator. A hit
on a pair uses the whole pair label, as in
[Near §§1–2](../overlap_adjoint_20261205/overlap_local_ward_incidence_dec28.md).
The other positions are multiplied on the
same draw with the same subtractions. In a
single graph function of all products treat
it as one argument. In particular subdivision
and cancellation of a path with its inverse
produce identical values and derivatives.
A constant observation has zero derivative
even if it has been presented as a nontrivial
expression in the link variables. Removing
every summand whose root lies on the recorded
path would fail that test.

The operation also restricts to sublists.
With separate marker parameters the occurrence
of $T_i$ and its motion requires the same
parameter as $R_i$. Setting that parameter to
zero removes both possibilities. Deleting a
measured argument removes its hits by the
product rule, and removes any scalar records
using that argument by the source expansion.
Only the original restricted test remains.
There is no new assignment of a scalar record
to a different surviving unpaired set. The
position masks are precisely those of the
restricted columns. Thus (4) is one local
rule on the measured dependence at every
incidence, including passage through an
interior bond. Local here refers to the
occurrence on the lattice support of the
measured factor, which can be a long path.
It does not mean a contact only at its
terminal site.

## 3. Borel coefficients

The following definition also handles a rank
convention in a local column or a discontinuity
of the measured graph test. At fixed assignment
write $J_S(U)$ for the remaining coefficient
including the actual gauge density, the whole
ordered fermionic integration and the joint
conditional substitution, with the $S$ slots
replaced. Strip off $B$ as in Columns before
any differentiation. Use product Haar $dU$.
The weak meaning of that term is
$$
     \int J_S\,\mathcal X_S B\,dU
       :=(-1)^{|S|}\int (\mathcal X_S J_S)\,B\,dU .                \tag{6}
$$
This is a transposition in **original fine
links**. The right side differentiates the
density with the weights in place. In particular
it differentiates the occupied coefficient too.
A dependence of the remaining retained physical
product on other fine links need only be Borel,
since by Columns §2 it is constant in the
selected bonds. All the other factors of
$J_S$ are smooth in these variables on the
support, with the extension by zero supplied by
the affected weights. The separated forces of
other slots have disjoint faces. The finite
integrability of the differentiated coefficients
is checked in [Separation §1](separation.md).
There is no differentiation of a pointwise
quotient of occupied coefficients.

For verification, at a fixed finite cutoff,
approximate the **joint** bounded $B$ in
$L^1$ of product Haar by smooth functions of
the links of its measured support, uniformly
bounded by its supremum. Use convolution with
a positive smooth approximate identity on the
finite product group. At fixed cutoff all
the coefficients paired with $B$ after
transposition are bounded, allowing constants
depending on the cutoff. Therefore the ordinary
formula on the approximants tends to (6).
If $B$ ignores a varied link, the approximants
may ignore it too. No derivative is taken
separately on a discontinuous factor with
a different discontinuous copy frozen.

When the external test is $Y$ on the graph,
(6) defines a countably additive measure
there by multiplying the transposed density
by the other measured factors and pushing
forward. This gives an identity before
taking any supremum over $Y$. A smooth
multiplier times an arbitrary graph test
must be treated by the product rule on the
whole coefficient, or directly by (6).
The individual weak terms here need not
be uniformly bounded with the cutoff.
