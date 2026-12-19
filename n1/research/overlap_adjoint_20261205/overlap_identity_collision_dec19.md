# Identity-comparator collision and the exact strength-slope budget

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap unrestricted normalization. OpenAI Codex `/root`, 19 December
2026, continuing PRs #637, #638 and #640.

**Status.** The identity matrix can be used solely in the min--max proof,
without inserting a comparator source into the endpoint density. The resulting
quartic moment is four times the expected same-quartet collision of two
conditionally independent physical count lists. It also equals an exact
strength slope plus the complete mark variance, including the variance of
every discarded conditional mean. A uniform interacting bound on that
collision remains open. No C14--C18 gate, continuum limit or score is claimed.

## 1. The actual terminal defect

Use the complete translated-origin endpoint top law at the fixed reduced
positive strength. Write `0<u<=1` for the scalar polynomial strength; in the
amplitude convention of the strength-flow notes, `u=a^2`. Let `A_u` be the
actual terminal circle quadratic. On every field, including exact terminal
kernels,

\[
 \operatorname {Re}A_u=A_u^*A_u=A_uA_u^*,\qquad
 0\le A_u^*A_u\le1.                                      \tag{1}
\]

Put

\[
 D_0=1-\operatorname {Re}A_u=(A_u-1)^*(A_u-1),
 \qquad Q_{\rm id}=E_u\operatorname {Tr}D_0^2.            \tag{2}
\]

The identity in (2) is only a deterministic reference in a singular-value
inequality. It is not a second source, a soft probe, a change of action or a
replacement endpoint law. Every expectation uses one power of the complete
physical density in original massless-vacuum units.

Let `v_i`, `1<=i<=l`, be the pre-scalar-step squared singular values once per
physical adjoint quartet, where `l=3*32^4`. The scalar step gives

\[
 r_i={v_i\over u+(1-u)v_i},\qquad
 x_i=1-r_i={u(1-v_i)\over u+(1-u)v_i}.                    \tag{3}
\]

Thus `0<=x_i<=1`, each `x_i` occurs four times in `D_0`, and

\[
 m_u={1\over4}\operatorname {Tr}D_0=\sum_{i=1}^l x_i,
 \qquad {Q_{\rm id}\over4}=E_u\sum_{i=1}^l x_i^2.        \tag{4}
\]

Equation (4) keeps every neutral and charged quartet and every image
multiplicity. No eigenvalue sector is removed.

## 2. Direct unrestricted vacancy theorem

Apply the rank-four min--max theorem of #637 with the deterministic circle
matrix `B=1`, whose least singular value is exactly one. It gives

\[
 \boxed{\quad
 {Z_0\over Z_u}
 \ge\left(1-(Q_{\rm id}/4)^{1/4}\right)_+^{2l}.
 \quad}                                                     \tag{5}
\]

Consequently the exact sufficient condition is

\[
 \boxed{\qquad
 E_u\sum_{i=1}^l x_i^2<1.
 \qquad}                                                    \tag{6}
\]

This is strictly weaker than the old mean-mark condition `E_u m_u<1`, since
`x_i^2<=x_i`. The improvement can be strict: for `l>=5`, the deterministic
circle law with `x_i=2/l` for every quartet has

\[
 E_um_u=2,qquad E_u\sum_i x_i^2={4\over l}<1.             \tag{7}
\]

This fixture is algebraic, not a claim about the interacting gauge law. The
threshold in (6) is sharp with only the physical quartet structure: one
`x_i=1` and all other `x_j=0` makes the vacancy zero and has `Q_id=4`.

If the right side of (5) is `K>0`, nonnegativity of the degree-`l` physical
strength polynomial gives `Z_u>=u^l Z_1`. With

\[
 \epsilon=u^lK,                                           \tag{8}
\]

the actual unrestricted strength-one law satisfies

\[
 P_1\{\sigma_{\min}(A_1)\ge\sqrt{\epsilon/2}\}
 \ge{\epsilon\over2-\epsilon}.                            \tag{9}
\]

The threshold and probability are fixed positive numbers whenever (6) has
cutoff-uniform strict slack.

## 3. Same-quartet two-list supplier

Conditionally on the complete endpoint sample, draw two synthetic
conditionally independent copies of its physical conditional mark list

\[
 X_i,Y_i\in\{0,1\},\qquad
 P(X_i=1\mid U)=P(Y_i=1\mid U)=x_i,                       \tag{10}
\]

independently in both the quartet label and list label. For the collision

\[
 C=\sum_{i=1}^lX_iY_i,                                   \tag{11}
\]

one has exactly

\[
 E[C\mid U]=\sum_i x_i^2,qquad EC={Q_{\rm id}\over4}.   \tag{12}
\]

The lists are a diagnostic randomization after the complete physical sample;
they are not inserted into the action. Thus (6) asks directly for mean
same-quartet collision strictly below one. It is not an extensive pressure
estimate and it does not isolate or discard a low quartet.

## 4. Exact strength-slope identity

At fixed gauge sample the physical top factor is, up to its common body,

\[
 p_u(U)=p_{\rm body}(U)\prod_{i=1}^l[v_i+u(1-v_i)].       \tag{13}
\]

On its positive body,

\[
 u\partial_u\log p_u=m_u,qquad
 u\partial_u x_i=x_i(1-x_i).                              \tag{14}
\]

Put

\[
 d(u)=E_um_u,qquad V_m(u)=\operatorname {Var}_u(m_u).    \tag{15}
\]

Differentiating the normalized complete-law expectation, which is legitimate
for the finite nonnegative polynomial on the compact gauge domain, gives

\[
 u d'(u)=E_u[u\partial_um_u]+V_m(u)
         =d(u)-E_u\sum_i x_i^2+V_m(u).                    \tag{16}
\]

Therefore

\[
 \boxed{\quad
 {Q_{\rm id}\over4}
 =d(u)+V_m(u)-u d'(u).
 \quad}                                                     \tag{17}
\]

This is a one-power identity under the actual physical law. Equivalently, if
`J` is the full physical count selected by the nonnegative strength
polynomial, then

\[
 E_uJ=d(u),\qquad u d'(u)=\operatorname {Var}_u(J),       \tag{18}
\]

and total variance gives (17) because the conditional count variance is
`sum_i x_i(1-x_i)`.

For any physical conditioning sigma-algebra `G`,

\[
 V_m(u)=E_u\operatorname {Var}_u(m_u\mid G)
       +\operatorname {Var}_u(E_u[m_u\mid G]).             \tag{19}
\]

The second term in (19) is exactly the variance of the discarded conditional
mean. Hence a sufficient strength-flow supplier, with nothing deleted, is

\[
 d(u)+E_u\operatorname {Var}_u(m_u\mid G)
 +\operatorname {Var}_u(E_u[m_u\mid G])-u d'(u)<1.         \tag{20}
\]

Refining `G` only transfers variance between the two positive terms in (19);
their sum and the collision in (17) are unchanged.

## 5. Perturbative, chiral and obstruction tests

At an identity anchor, if a regular complete physical channel obeys

\[
 A_u-1=gC_1+g^2C_2+R_3,qquad
 \|R_3\|_{S_4}\le K|g|^3,                               \tag{21}
\]

with uniformly bounded `C_1,C_2`, then

\[
 \operatorname {Tr}D_0^2
 =g^4\operatorname {Tr}(C_1^*C_1)^2+O(|g|^5).             \tag{22}
\]

If a proved chiral identity cancels that complete `C_1`, the first possible
term is `g^8 Tr(C_2^*C_2)^2+O(|g|^9)`. The actual fixed-strength safe-flat
anchor need not equal the identity, so its constant and lower-order cross
terms must instead be retained. Ordinary chiral-ring closure does not remove
them. One- or two-loop running is useful only with a uniform remainder and
the same physical density.

Thermal resonance, exact or accidental terminal kernels, and charged-sector
saturation are all retained. An exact terminal kernel has `v_i=0` and
`x_i=1`. Whenever a resonant or charged mechanism drives a physical `v_i`
toward zero, its `x_i` tends to one and is charged directly in (4), (12), and
(17). Every image copy is counted. Common body zeros have zero endpoint-law
weight; independent insertions saturating them are outside this endpoint-body
theorem. No topology component, source, charge or terminal sector is pooled.

The extensive clipped-pressure error does not control (17). A cyclic or
loop estimate of `Q_id/4=O(beta^(-3/50))` would preserve the full translated
gain. A persistent noncontact collision at fixed relative strength still
requires at least `beta^(3/50)` cyclic growth to defeat it.

## 6. Reproduction

Run

```sh
python3 -I -B n1/research/overlap_adjoint_20261205/check_overlap_identity_collision_dec19.py
```

The checker verifies the scalar-step defect, circle realization, identity
min--max/Jensen vacancy bound, strict-improvement and sharpness fixtures,
same-quartet collision, the exact normalized strength-slope identity and
the retained discarded-mean variance on rational finite ensembles. These are
finite algebraic checks, not an interacting gauge quadrature.

## 7. Independent review

- Technical review: OpenAI `/root/identity_collision_technical`, distinct
  from the author, checked the identity min--max specialization, scalar-step
  factors, strength transfer, sharpness, normalized slope and total-variance
  identities, common zeros, perturbative orders and all 2,102 checker cases;
  final pass.
- Scope review: OpenAI `/root/identity_collision_scope`, distinct from the
  author, checked the single complete physical source, diagnostic-copy
  wording, original units, kernels, conditional resonance/charge statement,
  image multiplicities, zero bodies, no pooling, nonduplication with #600,
  #603, #637, #638 and #640, and non-scoring status; final pass.

