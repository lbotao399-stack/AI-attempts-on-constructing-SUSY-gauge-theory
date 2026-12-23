# Ordered action Hessian and the variation of the elementary rows

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap E10.1. Li Botao, operator. OpenAI Codex GPT-6 /root,
23 December 2026 UTC. Keep [the two derivatives and all spectators](overlap_edge_forces_dec23.md)
on the [specified interval and paths](overlap_edge_target_dec23.md).
For the ordered pair $L_1,L_2$ with the second acting first,
$$
 \boxed{\begin{aligned}
 \left|\langle h K[(L_1 S)(L_2 S)-L_1 L_2 S]\rangle_m\right|
       &\le C\beta^D b^{-2}\|h\|_{C^1}\|\Phi\|_\infty,\\
 \left|\langle h K L_1 L_2 S\rangle_m
       - \frac{6\,\mathbf1_{e_1=e_2}(v_1,v_2)}{b g^2}
             \left(\int h\,dg\right)\mathcal J(\Phi)\right|
       &\le o((b g^2)^{-1})\|h\|_{C^1}\|\Phi\|_{C^M}.
 \end{aligned}}                                                     \tag{1}
$$
In the first line one may use either single piece for the inner
$S$ in both terms. The outer first derivative in the product is
always the full action. The estimates include equal bonds, all
commutator terms and coincident spectator sites.

## 1. A single force

Let $Y=L_2 S$ or either of its summands. We first prove
$$
        |\langle h K Y\rangle_m|
             \le C\beta^D b^{-2}\|h\|_\infty\|\Phi\|_\infty .       \tag{2}
$$
In [force §§2–3](overlap_edge_forces_dec23.md), if $q=1$ then
$t=1$ and $p=l-k+1$ is odd for a nonzero integral, hence at
least one. Thus $3q/2+p/2\ge2$. If $q=2$ the assigned powers
alone suffice. For $q=0$ the force count costs $b^{-1}$ and
$p$ is even, so positive $p$ or any one-power loss in the
placement count suffices. Use that same count for the
single-coordinate exclusions and transverse coincidences of
[placements §2](overlap_edge_placements_dec23.md).

At the remaining clover positions sum over **all** force indices
without any exclusions tied to the prefixes. The clover projections
use the last time runs away from the grid and apply uniformly in
those indices. The clovers are now invariant dots. The single
force transforms in the adjoint at the initial corner of $e_2$,
including when a fine derivative is at its last bond. Remove every
other observed argument by a free interior segment as in
[segments §3](overlap_edge_segments_dec23.md). If $e_2$ is observed,
rotate its far vertex to integrate its observation to Haar. That
vertex is distinct from the initial one. Rotate the initial vertex
to kill the force. These are symmetries of the full law after the
other projected pairs have become scalars. The local overlap
approximants can be restored before the rotations. This proves (2).

## 2. The complete differentiated row

For clarity use independent links $U'$ in $K$, with the actions
and $Y$ frozen at $U$. In the next identity alone write
$D=D_m(U)$, $D'=D_m(U')$ and $\Delta=D'-D$.
Stack the primed equation rows before $D'$ into $F'$ and the
primed gluino rows, together with any frozen force rows from the
bilinear, into $G'$. With odd sources $\xi,\eta$ and the same
ordered Berezin integration on both sides,
$$
 \begin{aligned}
 &e^{-\xi^TF'D'C^{-1}F'^T\xi/2}
  \int e^{\lambda^T CD\lambda/2+
           \xi^TF'D'\lambda+\eta^TG'\lambda}\,d\lambda\\
 &\quad =
 e^{\xi^TF'C^{-1}G'^T\eta+\xi^TF'\Delta C^{-1}F'^T\xi/2}
  \int e^{\lambda^T CD\lambda/2+
           \xi^TF'\Delta\lambda+\eta^TG'\lambda}\,d\lambda .
 \end{aligned}                                                       \tag{3}
$$
The charge symmetry $D'^T C=C D'$ gives the quadratic relation
$D'D^{-1}D'-D'=\Delta+\Delta D^{-1}\Delta$ and the mixed one
$D'D^{-1}=1+\Delta D^{-1}$. Completing the positive-exponent square
therefore proves the identity with the shown signs. The external
conversion to field order of the chosen coefficient is common to
both sides. In particular the quadratic correction in (3) varies
with **both** rows and the whole kernel between them.

Apply $L_1$ in the primed argument and set $U'=U$.
Each $\Delta$ needs a derivative to survive. The linear hit leaves
one additional fermion row and fixes its equation site within a
summable distance of the differentiated bond. The quadratic hit
fixes both sites there in the same sense. Indeed by segments (1)
the absolute entry sum of $X_h D$ is bounded on both sites.
Localization permits the paths of these assigned slots to be
treated as fixed after selecting the new marked bond, whose
$b$ positions have weight $1/b$. The linear and quadratic hits
therefore give $C b^{-3/2}$ and $C b^{-3}$ respectively, besides
polynomial factors. With no hit on $Y$ one has the extra $b^{-1}$
in the force count, with its own hit one has at least another
$b^{-3/2}$. In that count the newly marked bond, any prefix and
its assigned paths are fixed before the free endpoints are
placed. Thus the cases with differentiated $\Delta$ cost at
most $C\beta^D b^{-2}$.

Every mixed contact with an ordinary row is independent of $U'$:
the two paths and spin signs coincide at the imposed site equality.
On all other paths a derivative can act only on their initial grid
run. It inserts a fixed adjoint generator at the root times the
fractional length of that run, by $L_e(v)P_j=(j/b)vP_j$.
This changes neither the placement count nor the one-force
singleton test. A hit on one local leaf of an explicit clover
instead has the fine factor $1/b$ and a prefix up to that leaf,
which is marked in the force count. The clover itself is still
one transported adjoint at its endpoint. For this last count,
if a leaf is hit, the endpoint is within two steps of a grid
line. Count its arrow to the grid, at cost $C b(1+A)^4$,
and use the remaining endpoint rules with that path now
placed. The extra grid prefix is included in the sink. This
also gives the desired bound.

For the transport hits with no $\Delta$ use the powers in §1.
Only clover coincidences, all equations assigned to ordinary
labels and no hit on $Y$ could remain. Perform the projection
as in §1 on both terms where the derivative hits one of the
two transports in any such pair. At equal sites the initial
runs agree. The sum is zero because for a skew adjoint
generator $G$ the inverse metric tensor satisfies
$G\,1+1\,G^T=0$ in the orthonormal frame. Other pairs are
unchanged. This proves
$$
               |\langle h (L_1 K)Y\rangle_m|
                    \le C\beta^D b^{-2}\|h\|_\infty\|\Phi\|_\infty .
                                                                    \tag{4}
$$

## 3. Transposition

The ordered Haar identity now reads exactly
$$
 \langle h K[(L_1 S)Y-L_1 Y]\rangle_m
       =\langle (X_{e_1}(v_1)h)K Y\rangle_m
                            +\langle h(L_1 K)Y\rangle_m .
$$
Every prefix in $Y$ is differentiated here. The lift has zero
Haar divergence and acts on the terminal argument by the stated
generator. The boundary justification is the one in force §5.
Use (2) and (4) for the first line of (1) and force (1) for
the second, since $\beta^D b^{-2} b g^2\to0$.
No renormalized equation on general composite fields follows.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
