# Complete Majorana and source atoms on the guarded compact contour

**24 November 2026. Author: GPT-6 Astra Pro, extraction agent.
Human operator: Li Botao. Task: Issue 27.**

This extends
[global_compact_majorana_atoms.md](global_compact_majorana_atoms.md)
and the complete coarse substitution of
[coarse_composition_and_guard_support.md](coarse_composition_and_guard_support.md)
to the actual guarded contour. Every original source stays inside its
independent forest Haar integral. This result concerns the Majorana
sector; the scalar normalized gauge kernel still needs its own contour
zero-free proof.

## 1. Exact two-path identity with fixed real guards

Use the local real staircase `E_0`, real compact coordinates
`U_e=E_{0,e} exp(i v_e dot sigma/2)`, and the complete absolute mean
displacement

\[
 A_e(z)=\log[U_{*,e}(\bar U(z))E_{0,e}^{-1}].                 \tag{1}
\]

Its constant coefficients are included. The actual contour is

\[
 F_e(z,v)=e^{\chi_e(v)A_e(z)}E_{0,e}e^{i v_e\cdot\sigma/2}.
                                                                  \tag{2}
\]

Here `chi_e(v)` is the real cutoff from the guarded contour proof.
It is a function of the original real compact variables, lies in
`[0,1]`, and is independent of the coarse Taylor variables. Its guard
contains at most 50625 fine sites; the transpose incidence bound,
including all twelve possible link/color anchors at a site, is at
most 607500. Keep those entire geometric supports.

For each fixed real `v`, connect the mean to (2) by the two paths

\[
 \begin{split}
 P_e(t)&=e^{[1+t(\chi_e(v)-1)]A_e(z)}E_{0,e},\\
 Q_e(t)&=e^{\chi_e(v)A_e(z)}E_{0,e}e^{itv_e\cdot\sigma/2},
             \qquad 0\le t\le1.
 \end{split}                                                    \tag{3}
\]

Their endpoints are exactly `P(0)=U_*`, `P(1)=Q(0)` and `Q(1)=F`.
The guards are fixed along these paths. Thus their generators are
`(chi-1)A` and `i v dot sigma/2`, respectively; no derivative of the
cutoff is needed. At `v=0`, both differentiated paths vanish because
`chi(0)=1`.

Keep the complete first-step matrix `L=D_W(m)+Q^dagger Q`, with
`|m|<=1/2592`, and the actual full forest maps. On an independent
auxiliary polydisc for `A`, choose the three complete Pauli coordinates
within the common radius `s_aux` of the composition theorem. Its
larger Cauchy polydisc is chosen there so that the full complex links
in either path lie in the proved compact fine-gap neighborhood.
Multiplication of an auxiliary slot by the real number `chi`, or
`1+t(chi-1)`, cannot increase its coefficient majorant. The full
inverse constants `Lambda_row,Lambda_root` and the source constant
`B` in (12), (18) of the global atom theorem consequently apply on
both paths before guard support enlargement.

The `Q`-path generator has the same compact bound nine as that
theorem. On the `P` path the complete three-generator auxiliary norm
is at most `3 s_aux<=1`. Therefore the sum of the complete scalar
and retained/source variations on the two paths has strong
coefficientwise compact envelope at most `10 B` before enlargement.
The exact formulas are the sums of (15)--(16) of the global atom
theorem over these two paths, with all their displayed signs.

## 2. Complete guard and coarse supports

Set

\[
 K_{\rm guard}=607500,\qquad a_{\rm guard}=a/K_{\rm guard}.
                                                                  \tag{4}
\]

Enlarge every original fine support by all guards of its auxiliary
link slots. Enlarging all its possible link slots is a conservative
way to do this. The enlarged support is connected, has at most
`K_guard` times as many fine sites, and a new root has at most
`K_guard` possible original anchors. The original weight `exp(4a|Y|)`
therefore pays the new weight `exp(4a_guard|Y_enlarged|)`, and the
rooted norm increases by at most `K_guard`.

Require the actual complete anchored norm of (1) at support exponent
`a_0`, with all its constant atoms and three generator coordinates,
to satisfy

\[
                M_A\le s_{\rm aux}/16.                       \tag{5}
\]

The absolute-displacement bounds in the composition theorem give
this by a joint positive reduction of the fixed curvature domain and
coarse radius. Reduction of positive Taylor degrees alone does not
give (5). Each substituted atom has its actual connected coarse
support and meets its original link slot.

Choose

\[
 64\beta\le\min\{a_{\rm guard},a_0\},\qquad\beta\le1/64,
 \qquad
 C_{\rm guard}=607500e^{64\beta}
   \left[33^4+12\left(\frac{1+e^{-4\beta}}
                            {1-e^{-4\beta}}\right)^4\right].
                                                                  \tag{6}
\]

Here `a_0` is the established support exponent of the full absolute
mean atoms. The same root argument as in the composition theorem
applies after (4): local staircase/forest embeddings cost `33^4`,
and a root in a substituted displacement costs the displayed lattice
sum. Explicitly, (6) ensures `8 beta<=a_0`, so (5) also bounds the
complete anchored displacement at exponent `8 beta`. A connected
displacement support containing its own link anchor and a specified
root pays `exp[-4 beta dist(anchor,root)]` when reduced to exponent
`4 beta`. Summing the twelve link/color anchors at each site gives
the rooted bound `12 S_(4 beta) M_A` at exponent `4 beta`. This is
the reserved support margin used here; an anchored bound only at
`4 beta` would not suffice. For `n` substituted slots, marking one costs no extra factorial
because `n(1/16)^(n-1)<=1`. The original scalar coefficient envelopes
are multiplied and summed before their compact suprema are used.
Thus this is a sum of individual coefficientwise envelopes, including
all coarse Taylor coefficients, and not a supremum of their sum.

The resulting complete contour variation obeys

\[
 \boxed{
  \|\text{full guarded Majorana/source variation}\|_{\rm root,4\beta}
                       \le B_{\rm guard}:=10C_{\rm guard}B.}
                                                                  \tag{7}
\]

Every labelled atom is separately zero at `v=0`. Its support includes
every cutoff variable, every stationary constant atom, every source
path and every endpoint needed by its full matrix contraction.

## 3. GOOD improvement and the central source polynomial

Suppose all real compact variables in an atom's attached guards have
component modulus at most `r<sqrt(tau)`. The exact chord inequality
`2-tr exp(i v dot sigma/2)<=|v|^2/4<=3r^2/4` makes every such guard
equal to one. The entire `P` path is then constant, while the `Q`
generator has complete norm at most `3r`. Hence

\[
 \boxed{
  \|\text{full guarded GOOD variation}\|_{\rm root,4\beta}
                       \le3r C_{\rm guard}B.}                 \tag{8}
\]

If the fine-variable Taylor version is used, take its whole component
polydisc inside the region where the guard is identically one. The
GOOD estimate does not differentiate a transition cutoff.

The complete central source polynomial remains exactly

\[
 \sqrt3\,\eta^TFG_*Q^\dagger\chi
       -\frac12\eta^TFG_*C^{-1}F^T\eta,
 \qquad G_*=L(U_*)^{-1}.                                     \tag{9}
\]

Its conservative rooted bound is

\[
 C_{\rm guard}(2\Lambda_{\rm row}+\Lambda_{\rm root})
                (432\sqrt3 N_\eta+N_\eta^2/2).              \tag{10}
\]

The same strictly positive radius for every original source is used,
with its explicit forest-path factor `N_eta=2916 exp(36a) r_eta`.
Equation (9) stays inside the independent forest Haar integration.
Neither it nor a physical retained Pfaffian is divided out.

All exponential powers of the resulting interaction are retained.
For Gaussian integration, multiply the separate nonnegative envelopes
from (7)--(10) by the actual scalar positive-cut envelope. This supplies
the required coefficientwise order of summation before the `L^p`
estimate. No part of this lemma asserts scalar-kernel zero-freeness,
atomwise independence of the auxiliary coarse base, or next-step
interacting input membership.
