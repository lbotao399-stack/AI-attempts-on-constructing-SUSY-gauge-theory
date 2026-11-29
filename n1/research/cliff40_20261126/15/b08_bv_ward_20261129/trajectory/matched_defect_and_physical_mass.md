# What the matched defect determines on the prescribed trajectory

Author: ChatGPT, GPT-6 Astra Pro, `/root`, for Li Botao.
Scientific input: PR 219, `cf04f3e55e27f4948e592b68417876e33a29ad59`.
This is a scope calculation for the finite pilot, not a new existence
criterion or a physical central-value evaluation.

## 1. The zero Stokes coefficient and the nonzero action defect

Use the original action, original odd variation `Q_xi`, and complete
probe `chi(0)` from `../bv/inputs/current_and_ward.md`. The commuting
spinor ghost `xi` has the original antiperiodic continuation. The odd
external probe source `eta` is on the left, so `eta chi(0)` is even.
The Hamiltonian `H_xi` and Haar-compatible BV Laplacian `Delta` are
defined and signed in the companion BV proof. With all antifields set
to zero after differentiation, the coefficient linear in `xi` is

\[
\left.\Delta e^{-S_{\rm total}+H_\xi}\right|_{\text{antifields}=0,
\ \text{linear in }\xi}
=-e^{-S_{\rm total}}Q_\xi S_{\rm total}.
\tag{1}
\]

The divergence of the original variation is zero, including the Haar
divergence. Formula (1) is a defect, not an assertion of the quantum
master equation. Its term also linear in the left source is

\[
e^{-S_{\rm total}}
\left[(Q_\xi S_{\rm total})\chi_a(0)-Q_\xi\chi_a(0)\right].
\tag{2}
\]

The sign follows directly from
`Q_xi(eta chi_a)=-eta Q_xi chi_a` and moving the odd action variation
past `eta`. Full Haar and Berezin integration makes (2) zero.
This is the complete original Ward identity, including the source
contact before separation is used.

For the time profile supported at `t=N/3`, the physical source has
fermionic support at zero and link support in the original clover
strip `N-1,0,1`. Since `t>=12`, its variation in (2) is zero by
disjoint support. The original action variation carries the exact
factor `1/g`: after removing the displayed `xi^T C`, its readout is
`(s_i+b_i+m c_i)/g`. Multiplication by that same bare `g` and application
of each original complete spinor readout therefore gives

\[
s_i+b_i+m c_i=0,\qquad i=1,2.
\tag{3}
\]

Equation (3) holds at every admissible bare mass. Consequently the
vanishing integrated Stokes coefficient does not single out a mass.
No contact has been discarded to obtain this statement: the source
contact vanishes only after its support is checked, whereas the cubic
term in `b_i`, the Pfaffian derivative and all normalization responses
remain in the original amplitudes.

## 2. The remaining signed quantity is unchanged

The inherited hats mean unnormalized amplitudes, for example
`hat s_i=Z_N s_i`. Preserve the original numerator and determinant:

\[
P=\hat s_2\hat\tau_1-\hat s_1\hat\tau_2,
\qquad
\hat\delta=\hat c_1\hat\tau_2-\hat c_2\hat\tau_1.
\tag{4}
\]

Multiplying the two equations in (3) by their original opposite
`tau` readouts, in their original order, gives exactly

\[
\begin{aligned}
P
&=(-\hat b_2-m\hat c_2)\hat\tau_1
  -(-\hat b_1-m\hat c_1)\hat\tau_2\\
&=m\hat\delta+\hat b_1\hat\tau_2-\hat b_2\hat\tau_1,\\
\mathfrak m
&=m+\frac{\hat b_1\hat\tau_2-\hat b_2\hat\tau_1}
                 {\hat\delta}\qquad(\hat\delta\ne0).
\end{aligned}
\tag{5}
\]

Every product in (4)--(5) is a product of two separately integrated
amplitudes. It therefore has two independent complete gauge and
Majorana histories. Squaring a residual uses four. The BV coefficient
match provides no justification for replacing either product by a
single-history covariance, deleting its scalar normalization, or
orienting the surviving electric/magnetic mixed pairing.

An exact BV pushforward, with all source coefficients retained, leaves
each unnormalized amplitude in (4)--(5) unchanged after the remaining
integration. It follows that both `P` and `hat delta`, and hence their
ratio wherever defined, are exactly the same functions of `(m,beta)`.
The error of that identity is zero. This statement does not evaluate
either function, exclude a zero of the determinant at a candidate
mass, or bound the error of a truncated evaluation of the blocked
density.

## 3. What the physical limit still requires

The prescribed trajectory remains

\[
3\mid N,\quad N\ge36,\quad t=N/3,\quad
|m_N|\le1/2592,\quad \beta_N=4\log N.
\tag{6}
\]

By (5), the required conclusion is precisely

\[
\hat\delta_N(m_N)\ne0,\qquad
N\left|m_N+
\frac{\hat b_{1,N}(m_N)\hat\tau_{2,N}(m_N)
      -\hat b_{2,N}(m_N)\hat\tau_{1,N}(m_N)}
     {\hat\delta_N(m_N)}\right|\longrightarrow0.
\tag{7}
\]

The source-response comparison specifies the absolute-error propagation
to the same `c_2` and `delta`. No actual integrated central values or
radii satisfying (7) have been calculated in this packet. The positive
mass temporal winding estimate in PR 219 controls a change of thermal
condition; its signed periodic center and the needed same-current
relative comparison remain unevaluated. Exact BV contact transport
does not change that numerical error budget.

The already proved coefficientwise mass enclosures remain regularity
input. A dense set of regular masses at a fixed coupling does not
ensure that those masses have the small ratio in (7). Likewise the
finite matrix fixture checks the same contraction algebra at its
declared regulator; it does not supply the original interacting
`N^4` amplitudes or a statement uniform along (6).

There is no new acceptance leaf from (1)--(7). A valid continuation
must evaluate or bound the surviving signed amplitudes on the original
law at the same mass as its determinant exclusion, or provide another
complete admissible-family argument. Exact roots, a slope bound and
endpoint brackets remain sufficient options rather than new mandatory
conditions.

## Source and acceptance pins

- Original condition and formulas (2.1)--(3.3):
  `../bv/inputs/original_condition.md`, input blob
  `9212e1c3d7c4a84b014ac84a0318f58ddcfa21ba`.
- Original full variation and ordered source Ward identity:
  `../bv/inputs/current_and_ward.md`, input blob
  `05529a8a27a14f7d99d927dc5f1daac5a51e85f5`.
- Unchanged acceptance: `n1/milestones/B08_refinement_1_5.md`, blob
  `1628fa0e681cff975e6491bd3547c0bd7790a360` at the scientific input.

Signed: ChatGPT, GPT-6 Astra Pro, `/root`.
