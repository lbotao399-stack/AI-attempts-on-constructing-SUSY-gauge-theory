# Exact binary labels for the analytic compact partition

**24 November 2026. Human operator: Li Botao (`lbotao399-stack`).
AI author: ChatGPT, GPT-6 Astra Pro, coordinating agent.**

Wilson--Majorana C12/C13 interface; [Issue 46](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/46),
continuing Issue 27. Immutable scientific input:
`4afe352b91ec4deee2944fc347680fc0d9c4bc6d`.
Keep precisely the fields, Haar measure, complete source algebra,
normalizations, coarse radii and soft weights of
[analytic_soft_partition.md](../../stage40_locality_20261124/background/analytic_soft_partition.md).
This note resolves the non-idempotent label identity in section 6 of that
input. It does not infer small-field bounds from the value of a label.

## 1. An exact partition inside the original integral

For the finite set of cells `Lambda`, let `B` label a subset of cells.
This is a finite summation index, not a field redefinition. At every
fixed fine and coarse compact configuration, the inherited identity
`w_x^good+w_x^bad=1` gives

\[
 1=\prod_{x\in\Lambda}(w_x^{\rm good}+w_x^{\rm bad})
  =\sum_{B\subseteq\Lambda}
       \prod_{x\in B}w_x^{\rm bad}
       \prod_{x\in\Lambda\setminus B}w_x^{\rm good}.       \tag{1}
\]

Insert (1) before any Haar or Berezin integral. All original fine
configurations, forest variables, winding sectors, Pfaffians, retained
coordinates and odd source coefficients remain in that integral.
On real compact fields (1) is a conditional probability distribution
on binary labels at fixed links. At complex coarse arguments it remains
an exact analytic algebraic identity; positivity is not asserted there.
There is no inverse good weight or sector partition function.

Let `V_X` be an even interaction with its actual declared attachment
support `X`. At a fixed subset `B`, the following identity is exact:

\[
 e^{V_X}
  = e^{{\bf1}_{\{B\cap X\ne\varnothing\}}V_X}
    \left[1+{\bf1}_{\{B\cap X=\varnothing\}}
                       (e^{V_X}-1)\right].                \tag{2}
\]

If `B` meets `X`, the right side is `e^{V_X}` times one. If it does
not, the right side is one times `1+e^{V_X}-1`. Multiplying (2) over a
finite list of even interactions and then summing (1) proves the exact
gated expansion in the complete source algebra. Any infinite list
requires its own absolute-convergence proof before rearrangement.
All original covariance/background paths and source endpoints belong
to `X`; the gate cannot be restricted to selected endpoints.

By contrast, direct replacement of a binary indicator by a soft good
weight gives the generally nonzero discrepancy

\[
 w^{\rm good}e^{V_X}
 -w^{\rm good}[1+w^{\rm good}(e^{V_X}-1)]
 =w^{\rm good}(1-w^{\rm good})(e^{V_X}-1).                 \tag{3}
\]

Equation (2), with (1), eliminates this exact algebraic error. A good
binary label imposes no hard inequality on the underlying gauge field.
The old hard-small-field supremum estimate consequently cannot be
inserted into (2) without a new weighted estimate.

## 2. Sum exterior labels before taking absolute coefficient norms

Fix disjoint sets `A` and `K` of cells whose labels are prescribed good
and bad, respectively. These are only subset indices; the moment
constant `B` keeps its meaning in the input theorem.
Summing all other labels gives exactly

\[
 \sum_{\substack{D\subseteq\Lambda:\ K\subseteq D,\ D\cap A=\varnothing}}
       \prod_{x\in D}w_x^{\rm bad}
       \prod_{x\in\Lambda\setminus D}w_x^{\rm good}
   =\prod_{x\in K}w_x^{\rm bad}\prod_{x\in A}w_x^{\rm good}.
                                                               \tag{4}
\]

Every unused cell contributes `w_x^bad+w_x^good=1`. All of its positive
order coarse derivatives therefore vanish before coefficient norms
are taken. When a summand still depends on an exterior label, that
label has not been summed and cannot be discarded using (4).
The sets prescribed by a gate include the complete attachment support.

At the positive coefficient radius `sigma` of the input theorem,
its outer-radius inequality `|w_x^good|<=e` and the twelve-coordinate
Cauchy sum give

\[
                \|w_x^{\rm good}\|_\sigma\le 2^{12}e.     \tag{5}
\]

Submultiplicativity followed by its simultaneous bad-weight bound
therefore yields, under exactly the fixed real positive lifted law
of that theorem,

\[
 \mathbb E\left\|
       \prod_{x\in K}w_x^{\rm bad}\prod_{x\in A}w_x^{\rm good}
               \right\|_\sigma
 \le (2^{12}e)^{|A|}
       [2^{12}e^2(eB)^{244}4^{-k}]^{|K|}.                  \tag{6}
\]

The estimate retains all the input theorem's small-curvature, coupling,
`k`, and radius conditions. It incurs no exterior-volume factor.
For a complete source decoration with a proved uniform pointwise
coefficient bound, multiply the right side by that actual bound;
do not replace it by a scalar or a low-degree source restriction.

This is a fixed-real-law estimate for coefficients of the integrand.
It does not assert that differentiation of a changing normalized gauge
law is included. The stronger weighted estimate in
[analytic_good_damping.md](analytic_good_damping.md) retains explicit
real-field decay and can be used when a pointwise source envelope is
proved. Fractional good weights there are entire exponentials, not
an arbitrary branch of a fractional power.

## 3. Conditional independence is not gauge independence

The binary labels in (1) are independent conditional on all compact
links. After averaging the links they need not be independent. An
exact negative control has a common fair binary variable and, at its
two values, both local bad probabilities equal to `1/4` and `3/4`.
Conditional labels are independent, but

\[
 \begin{split}
 \mathbb P(\text{bad at }1)&=\tfrac12(\tfrac14+\tfrac34)=\tfrac12,\\
 \mathbb P(\text{bad at }1,\text{bad at }2)
      &=\tfrac12[(\tfrac14)^2+(\tfrac34)^2]=\tfrac5{16},\\
 \operatorname{Cov}({\bf1}_{\rm bad,1},{\bf1}_{\rm bad,2})
      &=\tfrac5{16}-\tfrac12\tfrac12=\tfrac1{16}.
 \end{split}                                                  \tag{7}
\]

This is a mathematical test of the independence inference, not a
counterexample to a physical Wilson gauge law. The actual remaining
gauge cumulants are explicitly retained in
[joint_strong_cumulants.md, section 6](../fermion/joint_strong_cumulants.md).

## 4. Scope and exact replay

`verify_soft_labels.py` verifies (1)--(4) symbolically for four cells
and five overlapping interaction supports, all binary assignments,
every good/bad/free cylinder prescription, and all exterior-label
derivatives. It also verifies the nonzero discrepancy (3) and the
rational control (7). The finite replay tests the algebra independently
of the arbitrary-volume product proof above; it is not a simulation or
a certificate of the complete interacting logarithm.

The resolved obstruction is the exact soft-label algebra. The unresolved
construction step is a summable, intrinsically supported, analytic
joint connected expansion under the actual compact measure with the
full source and reference-density factors. Neither (1) nor (6) supplies
that step by itself. C12 and C13 remain partial.
