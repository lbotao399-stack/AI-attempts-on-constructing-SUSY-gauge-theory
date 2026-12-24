# Uniform minors of the comparison inverse

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14.2 and C15. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [the original body (1)–(2)](overlap_growing_pins_target_dec24.md)
at **9a9032e6ace14623acc6703b0c7fd9c823c4a24b**.

## 1. Marked cells and coercivity

On a positive elementary face $f$ use the fundamental deficit
$E_f=1-\operatorname{Tr}U_f/2$ and $s_f=s_*-E_f$,
$s_*=1-\cos(4\arcsin(1/480))$. Use the exponent of
[the moving threshold §1](overlap_hard_correlations_masks_dec24.md),
writing it as $\eta_0$ here to distinguish the fine tags.
For the shell constant $C_\partial$ there take
$$
 \begin{aligned}
 0<\eta_0&<\min(1/4,\tfrac14\log_2(1+1/(4C_\partial))),\\
 R&=2^{\lceil(\log_2\beta)/20\rceil},\qquad
 \tau=R^{-\eta_0/2},\qquad\kappa=\eta_0/80,\qquad
 3\le b\le\beta^{\kappa/4}.
 \end{aligned}                                                       \tag{1}
$$
Throughout take $\beta$ sufficiently large, uniformly in $i\ge j$.
Call a face rough if $E_f\ge\tau$. Let $B$ consist of all sites
of each $b$-cell with a rough face having a vertex within four
fine graph steps of the cell. Outside these cells the inspected
adjoint chords are at most $\sqrt{8\tau}\le\sqrt8\,\beta^{-\kappa}
\le2^{-12}/b^2$. Every site in $B$ has a witness within
$4b+4$ steps. A given witness can serve at most $C_0 b^4$ sites.
Here and below constants with subscripts or in estimates are
independent of $P,M,b,N,m,\beta$ unless specified otherwise.

Write $L'=L_b+P+P_M+P_B$ and $A'=CL'=A_M+\Delta$ with
$\Delta=CP_B$. Even on overlaps the indicated terms are **added**.
From [adaptive lift (1)](adaptive_physical_block_lift.md),
$$
  \operatorname{Re}L'\ge (28 b^2)^{-1}1,\qquad
  \operatorname{Re}L'\ge D^\dagger D+t_bQ_b^TQ_b+P+P_M+P_B .
                                                                    \tag{2}
$$
Indeed a top cell split in the adaptive proof is contained in $B$,
its disjoint additional projections have coefficients at most one,
and $\operatorname{Re}D_m=D^\dagger D+m(1-D^\dagger D)$.
No new weight is used. $L'$ just supplies a matrix inverse.

Let $L$ be the sum of the four covariant lattice Laplacians
$1-(T_\mu+T_\mu^\dagger)/2$ with the original shifts $T_\mu$.
[Localized Wilson (3)](plaquette_low_mode_count.md),
blob **eabdc56e95619b72c8ac73711bea90fe9a2a365f**,
from [the November calculation, lines 37–215](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Operator/Gap.lean#L37-L215),
blob **db71bd3e8cf38dc64154e75552717e434acbc64d**, gives
$$
 L\le14D^\dagger D+W,\qquad
 W\le\tfrac12 P_B+30(4096b^2)^{-1}1 .
$$
Here $W$ is thirty times the largest inspected adjoint chord
at each site. Consequently for the positive real matrix
$$
 T=L+b^{-2}1+P_B+t_b Q_b^TQ_b,\qquad
 T\le 45\,\operatorname{Re}L'.                                    \tag{3}
$$
The last bound uses $14+28(1+30/4096)<45$ and (2).
$T$ commutes with $C$. For a fine coordinate vector $u$,
$$
 \|T^{-1/2}u\|^2
 \le\langle u,(L+N^{-2})^{-1}u\rangle
 \le\int_0^\infty\min(1,192v^{-2})\,dv=2\sqrt{192}.
                                                                    \tag{4}
$$
The diagonal heat bound in the same localized Wilson proof
uses unitary shifts including all windings. The trivial bound
one is needed at small $v$. Also
$\|\sqrt{t_b}Q_b T^{-1/2}\|\le1$ and
$\|P_B T^{-1/2}\|\le1$ by (3).

## 2. Two skew forms

Put $G=(A')^{-1}=(L')^{-1}C^{-1}$. For $S=G$ or
$S=G+G\Delta G$ we have
$$
 \begin{aligned}
 \|T^{1/2}G T^{1/2}\|&\le45,\qquad
 \|T^{-1/2}\Delta T^{-1/2}\|\le1,\\
 \|T^{1/2}S T^{1/2}\|&\le45+45^2,\\
 |\operatorname{Pf}(F S F^T)|
     &\le(45+45^2)^l \sqrt{\det(F T^{-1}F^\dagger)}
       \quad(F\ \text{with }2l\text{ rows}).
 \end{aligned}                                                       \tag{5}
$$
Invert the accretive $T^{-1/2}L'T^{-1/2}$, using commutation
of $C$ with $T$ for the first line. Use $\Delta=P_B C P_B$.
For the last inequality take the exterior product of the $2l$
rows of $F T^{-1/2}$, estimate its pairing with the $2l$-th
exterior power of $T^{1/2}S T^{1/2}$, and use
$\operatorname{Pf}^2=\det$. The two row volumes agree since
$T$ is real. Thus (4) and Hadamard give a constant per fine
coordinate, independent of the number of coordinates. A row of
$\sqrt{t_b}Q_b$ also costs only a constant.

For fine graph distance $d$ between the sites of any slots $u,v$,
$$
 |G_{uv}|\le56 b^2 e^{-2^{-22}d(u,v)/b^2}.                         \tag{6}
$$
Indeed the weighted [Wilson contour](first_lift_spin_structure.md),
blob **84d39196a76cc4f26316530a9ce7d9cbe177f52e**,
bounds the norm change of $D_m$ by $1400(e^\alpha-1)$
for conjugation by $e^{\alpha f}$ with $f$ one-Lipschitz and
$\alpha=2^{-22}/b^2$. Each transported projection $Q_b^TQ_b$
has block norm row and column sums one and range at most $4b$.
The extra diagonal terms commute with the weight. Hence the
total change is at most
$(2800+8bt_b)\alpha\le2824\alpha<1/(56b^2)$.
Use the inverse series about (2) and the distance to the input.
The same pointwise bound with another constant holds for
$\Delta G$, vanishing off $B$ in the first argument.
For any fixed $c>0$ the site sum of $e^{-c d/b^2}$ is at most
$C_c b^8$ by counting four-dimensional shells. Both absolute
slot sums of the deterministic envelope in (6) are at most
$C_1 b^{10}$ even on the largest permitted tori.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
