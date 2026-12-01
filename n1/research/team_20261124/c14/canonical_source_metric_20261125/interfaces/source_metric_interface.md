# Exact complete-degree source metric and the next-input interface

Human operator: Li Botao. AI derivation: ChatGPT GPT-6 Astra Pro,
agent `quartic_full_space_review`. Date: 2026-11-24 (America/Los_Angeles).
Bounded C14/C15 integration calculation; no ledger change.

Exact input packets:

- [PR 79, complete interfaces](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/41ca9f2222ed41fe1427d6cc2cf5f1f88b30477a/n1/research/stage45_interface_20261124/README.md),
  commit `41ca9f2222ed41fe1427d6cc2cf5f1f88b30477a`.
- [PR 80, exact source metric](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/787fb8827a36e69d3ba0f25cefe5a3112d5ce82f/n1/research/team_20261124/c14/canonical_source_metric_20261125/proof.md),
  commit `787fb8827a36e69d3ba0f25cefe5a3112d5ce82f`.

The new result below is an exact determinant formula for the **complete
top-degree physical source insertion** and its implication for conversion
from operator norms to complete exterior coefficient norms. The subsequent
sections identify exactly what the two input packets can be combined to
prove.

## 1. The full saturated insertion has norm equal to a determinant

Keep one complete spatial time slice with \(V_s\) sites. The inherited
canonical column \(c\) contains \(q=6V_s\) annihilators. Keep the source's
original field \(\lambda=\sqrt{2\kappa}\chi\), full spinor and color
content, and all source-ordering signs.

Let \(\mathcal O\) be the top exterior monomial of all \(12V_s\) original
Majorana coordinates on that slice, with coefficient one in the pinned
canonical ordering. This uses the full exterior degree, not a selected
field sector. At each site its gauge transformation has determinant
\((\det\operatorname{Ad}U)^4=1\). Its degree is even, and its temporal seam
sign is \((-1)^{12V_s}=1\). It is a legitimate gauge-invariant physical
slice insertion.

The exact coherent source map sends this monomial, up to its fixed ordering
sign, to the product of **all** \(q\) transformed annihilators followed by
the product of **all** \(q\) transformed creators. The canonical
\(\sqrt{2\kappa}\) factors cancel the source-map factors exactly, as in
PR 80. That packet proves

\[
 \left\{
 F_\kappa^{-1/2}c_iF_\kappa^{1/2},
 F_\kappa^{1/2}c_j^\dagger F_\kappa^{-1/2}
 \right\}=M_{ij}I,
 \qquad M=2\kappa B^{-1},
\]
and zero anticommutator between any two transformed annihilators.

Apply the invertible matrix \(M^{-1/2}\) to the **whole** transformed
annihilator column and the adjoint change to the whole creator row.
The resulting complete set has the canonical anticommutation matrix.
No coordinate or mode is removed. Each of these normalized fermion
operators has operator norm one. The full alternating products acquire
the two determinant factors \(\det(M^{-1/2})\), so submultiplicativity
gives
\[
                    \|\widehat{\mathcal O}(U)\|\le\det M(U).
\]

Every transformed annihilator annihilates the nonzero vector
\(F_\kappa(U)^{-1/2}|0\rangle\). Successively anticommuting every factor
of the complete normalized product on the corresponding normalized vacuum
gives the vacuum again, with the fixed ordering sign. Hence the upper
bound is attained. The exact result is

\[
 \boxed{
 \|\widehat{\mathcal O}(U)\|
       =\det M(U)
       =\frac{(2\kappa)^{6V_s}}{\det B(U)}.}
 \tag{1}
\]

This proof uses complete fermion products and their exact Gram determinant.
Every original physical degree of freedom remains in the theory and in the
source map.

The normalized vacuum section is continuous and gauge covariant, as in
PR 80. Multiplication by invariant scalar wave functions supported where
the continuous invariant function \(\det M(U)\) is largest proves

\[
 \boxed{
 \|\widehat{\mathcal O}\|_{\rm physical}
               =\max_U\det M(U).}
 \tag{2}
\]

This is the original physical Hilbert space, not a larger colored sector.
The full spatial Wilson shift bounds therefore give

\[
 (m+7)^{-6V_s}
 \le\|\widehat{\mathcal O}\|_{\rm physical}
 \le(m+1)^{-6V_s},
 \qquad m>-1.
 \tag{3}
\]

In particular, at \(m=0\) this complete saturated source has physical
operator norm at most one.

## 2. A quantitative obstruction to an automatic norm conversion

Use exactly the canonical complete exterior coefficient radius \(h\) and
single connected support convention of PR 79,
[exact next-input bounds, section 3](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/41ca9f2222ed41fe1427d6cc2cf5f1f88b30477a/n1/research/stage45_interface_20261124/background/exact_next_input_bounds.md).
The whole spatial slice is a connected support of \(V_s\) sites. In this
section \(a\) is that note's support exponent, not a lattice spacing.

The unit coefficient of the full monomial gives exactly
\[
 \|\mathcal O\|_h=h^{12V_s},
 \qquad
 \|\mathcal O\|_{a,h}=e^{aV_s}h^{12V_s}.
 \tag{4}
\]
There is one coefficient and one actual support, so no cancellation,
degree truncation, or counting estimate occurs in (4).

If a proposed conversion bounds the complete coefficient norm by a
constant times the physical operator norm for every insertion, then (2)–(4)
force that constant to be at least
\[
 \boxed{
 e^{aV_s}\,[h^2(m+1)]^{6V_s}.}
 \tag{5}
\]
At \(m=0\), \(h=2\), this is \(e^{aV_s}4096^{V_s}\).

Consequently there is no such conversion with a constant independent of
both volume and source degree whenever
\[
                 h>\frac{e^{-a/12}}{\sqrt{m+1}}.
\]
For a nonnegative support exponent, \(h^2(m+1)>1\) is a sufficient
special case. The criterion
requires the **complete** exterior algebra, so its top degree is an
admitted test. This does not forbid a theorem at fixed source degree
with degree-dependent constants, a correctly stated radius change, or
a better estimate for the actual generated physical output.

PR 79's existing sharp coefficient-radius test remains unchanged:
\[
 a_{\rm out}-a_{\rm in}
       \ge12\log(h_{\rm in}/h_{\rm out}).
 \tag{6}
\]
The recorded component has \(h_{\rm out}=2\),
\(a_{\rm out}\le1/331776\), and
\[
 12\log(h_{\rm fine}/2)>6.
\]
The exact metric of PR 80 neither changes the twelve retained coordinates
per site nor supplies this missing support exponent. Equation (5) gives
a direct physical-source reason why the sharper insertion norm cannot
replace the missing complete coefficient-radius estimate.

## 3. What the sharper metric does improve

For a genuine physical time-word representation satisfying
[PR 79's complete-history condition (10)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/41ca9f2222ed41fe1427d6cc2cf5f1f88b30477a/n1/research/stage45_interface_20261124/sources/complete_history_transport.md),
a same-time group of \(r\) full linear rows now has the sufficient cost
\[
       \left(\frac2{m+1}\right)^{r/2}
                           \prod_{s=1}^r\|h_s\|_2.
 \tag{7}
\]
A singleton uses \(1/\sqrt{m+1}\) instead of the extra factor
\(\sqrt2\). The original exact contact map is still applied to each
whole coincident group.

On the common mass interval, the prior complete-row constant was
\(\sqrt{18145}/9\). Thus (7) improves that imported per-row estimate
by the explicit multiplicative ratio
\[
        \left(\frac{162}{18145(m+1)}\right)^{r/2}.
 \tag{8}
\]
The source polynomial coefficient costs and the actual word
representation remain exactly those of PR 79. Its final-source contact
multiplier remains
\[
 \prod_x\left(1+\frac{1-b^{-1}}{2R^3}\rho_x^2\right)^6.
 \tag{9}
\]
No scalar normalization or missing source coefficient is changed.

For the actual mean row \(R^{-3/2}b^{-1/2}Q_b\), each of its \(b^4\)
endpoint blocks has norm \(R^{-3/2}b^{-5/2}\). Paying the endpoints
separately with the sharper linear constant therefore has the exact
budget
\[
 \frac{R^{-3/2}b^{3/2}}{\sqrt{m+1}}
      =\frac{a^{-3/2}}{\sqrt{m+1}},
 \qquad R=ab.
 \tag{10}
\]
Here \(a\) again denotes the original lattice spacing, as in PR 79's
history formula. Equation (10) is the cost of that particular endpoint
triangle estimate; it is not a lower bound on the actual correlation.

If each of its \(b\) time slices could instead be represented by an
admitted slice-local physical row, the spatial-square/time-sum arithmetic
would give
\[
 \frac1{\sqrt{m+1}}
 \sum_{t=1}^{b}
 \left[b^3\left(R^{-3/2}b^{-5/2}\right)^2\right]^{1/2}
      =\frac{R^{-3/2}}{\sqrt{m+1}}.
 \tag{11}
\]
The distinction between (10) and (11) is precisely a factor \(b^{3/2}\).
The actual transported coefficients depend on multiple times and can
carry charged intermediate states. Orthogonality at a fixed gauge
history does not prove the required representation or its physical
operator cost. PR 80 improves the constants once that representation
is supplied; it does not supply the representation.

For genuinely charged words the existing signed comparison still costs
\[
                         (1-\delta)^{-6V},
                  \qquad m=-\delta,
 \tag{12}
\]
together with the original representation dimensions. The improved
fermion Gram matrix contains no estimate of this ratio of sector
partition functions.

## 4. The empty coefficient is an independent exact requirement

Use the original scalar coefficient \(J(U)\), polynomial witness
\(A_n\), and binomial coefficient \(a_{n+1}\) of
[PR 79's polynomial duality](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/41ca9f2222ed41fe1427d6cc2cf5f1f88b30477a/n1/research/stage45_interface_20261124/sources/polynomial_spectator_duality.md).
Take the scalar upper bound in that witness to be \(\sup_U|J(U)|\).
For any admissible physical-word representation of this witness, its
projective word cost is at least its normalized expectation. The exact
duality error gives the concrete necessary inequality
\[
 \boxed{
 \inf\{\text{physical-word cost of }A_n\}
 \ge\frac{Z_{\rm abs}(m)}{Z_m}
 -\frac{a_{n+1}\sup_U|J(U)|}{Z_m}
                  \int dU\,e^{-S_W(U)/g^2}.}
 \tag{13}
\]
If no such representation exists, its infimum is infinite and the
inequality remains valid. The constant improvement in (7) does not
affect this source-degree-zero requirement.

Equation (13) does not prove divergence of the physical ratio. It
proves that uniform control of every compact-supremum-bounded
polynomial spectator through this physical-word route must itself
control that ratio. Neither input packet establishes that control
on an interacting critical trajectory.

Likewise PR 79's complete next-input logarithm still requires its
pointwise scalar normalization test (27), including a nonvanishing
conditional scalar density. A bound on an unconditioned normalized
physical operator word is not a lower bound on that conditional density.

## 5. Exact finite check and assessment

`verify_saturated_metric.py` constructs every state of a two-mode
auxiliary Fock space with
\[
 M=\begin{pmatrix}2&1\\1&2\end{pmatrix},
 \qquad
 P=\begin{pmatrix}0&i\\-i&0\end{pmatrix},
 \qquad
 \kappa=1/8,\qquad \det B=1/48.
\]
The matrices do not commute, and \(\det M=3\). The script forms the
full source product and its positive square-root conjugation, verifies
the complete squared-insertion spectrum \(0,0,0,9\), and verifies
eigenvalue \(-3\) on the transformed vacuum in its source ordering.
Thus its insertion norm is exactly \(3=\det M\). This finite
auxiliary check exercises the determinant rather than just a unit
determinant example. It is not a physical finite-volume Wilson model.

The general result is the proof of (1)–(5), using the full physical
Wilson transfer/source map. Equations (7)–(9) are the valid quantitative
composition of PR 79 and PR 80. Equations (5), (10)–(13), and the
conditional scalar normalization retain the missing requirements
explicitly. No original milestone is completed by this integration
calculation; it neither rules out a physical construction nor replaces
the full C14/C15 acceptance criteria.

