# One physical Wilson current with the curvature contacts retained

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201. Wilson–Majorana D02,
E07 and E10 at C14, D03–D04, E08 and E12. Li Botao, operator.
OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Input main **5c4114e2a451fb9574f7d5c19d67f328cf0a30c0**.
Map 1.7.0, assessment main **4eef54d95c2534afee3efbff966a9bdc761a4da1**,
ledger blob **f0cdf8ab520c34c9612c20eecc07db6262ac2d47**.
Output [November Majorana transfer](./). Relative proof citations
outside this packet use the input main.

## 1. Common regulator

Keep the [signed Wilson action and equations (1)–(22)](../stage30_20261124/wilson/ward/current_and_ward.md),
blob **05529a8a27a14f7d99d927dc5f1daac5a51e85f5**. The
[November WilsonFrame and lap_factor, lines 20–56](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Operator/Gap.lean#L20-L56),
blob **db71bd3e8cf38dc64154e75552717e434acbc64d**, apply to
each adjoint shift $T_\mu$ with the original spin signs. These
shifts are signed permutations with orthogonal color blocks,
commuting with the Hermitian Euclidean Clifford matrices and
chirality. Thus the scalar increment is
$(1-T_\mu)^\dagger(1-T_\mu)/2$. In particular its Fourier
multiplier at unit links is $1-\cos k_\mu$ for momentum $k$.
Use the actual Wilson bare mass $m$ in $D_W(m)$. The donor's
negative unit mass in its chiral kernel is not this mass.

Use [the six-plane regime](wilson_magnetic_cells_dec23.md),
blob **933a010f268729113d76175ab92fea0cc43c48b1**,
$$
 b=3^{5j},\qquad N=36\cdot 3^{6j},\qquad a=(36b)^{-1},
 \qquad \beta=4/g^2=4\log N,\qquad |m|\le 1/2592 .                  \tag{1}
$$
The short periods are $N$. Take the long spatial period $L$
a multiple of $N$ at least the common threshold of
[cylinder transport (1)–(2)](wilson_cylinder_transport_dec22.md).
This includes the entire mass cap. On cubes $L=N$ require
$Z_2/Z_1\le2$. Here $Z_1$ is the original thermal integral,
periodic links and spatial spin, antiperiodic time spin, with
negative Majorana exponent and charge division. $Z_2$ adds a
spatial antiperiod in the designated direction. All four physical
lengths diverge. The seam can be placed off every fixed test box.

Observe $W$, any list of at most $N^{B_0}$ distinct positive
terminal edge products on the $b$ grid, for fixed $B_0$.
Use the signed densities $H$ relative to product probability
Haar divided by $Z_1$, vacuum density $H_\emptyset$, and
Fourier norm $\mathcal A_s$ of [density §1](wilson_magnetic_density_dec23.md),
blob **f41b820e35bf23e8c1509c7b74b959438f2bb629**.
This norm sums absolute entries with factor $(1+l_e)^{1+s}$
per edge of doubled spin $l_e$, for fixed integer $s\ge0$.
The empty observation gives the integrated scalar. Tests $\Phi$
are smooth joint functions in the actual physical positions,
supported in any fixed compact box. With $d$ summed labels use
the maximum sup norm of their derivatives through order $8d+2$.

## 2. Two questions

Use the [ordered insertions (1)](wilson_equation_current_tensor_dec23.md),
blob **a5295534f89b6f00a0438f5f6fefb7391242b0ec**, at arbitrary
fixed numbers of equations, ordinary gluinos and all six clovers.
Use the same $x,y,z$, then true time paths to the common lower
corner of each $b$-cell for all of them. With no front or with
one full $S_\nu$ or $B$, retain the original equation–equation
subtraction and every mixed equation contact.

1. Determine the unmodified ordered equation, breaking, clover
   coefficient. Distinguish a power singularity in this signed
   integrated distribution from one in an absolute majorant.
   Test its dependence on the hopping term, bare mass, clover
   filter, force and differentiated Majorana action.
2. Obtain the joint elementary and one-front distributions on
   (1), allowing additional physical volume averages of fixed
   unscaled even local singlets. Keep the full curvature-pair
   and current-equation responses. Identify exactly which
   diagonal terms are removed, and give the corresponding
   signed Ward identity. Retain arbitrary fixed source orders,
   all spatial and temporal sums, all terminal observations
   above and any singular fine matrices.

[The earlier one-front result](wilson_spacetime_curvature_dec22.md)
used another sequence and removed clover–clover pairs as well.
[The raw result at saturation](wilson_equation_current_limit_dec23.md)
on (1) does not include a breaking with just one equation.
[The minor estimate](wilson_equation_current_minor_dec23.md)
does not determine its unmodified coefficient with a clover.
Require separate technical and scope review. Neither a finite
coefficient check nor a contact distribution supplies critical
mass tuning, the separated interaction witness or the complete
renormalized Ward functional.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
