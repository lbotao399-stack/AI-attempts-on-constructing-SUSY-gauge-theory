# The cancellation between a Wilson force product and its ordered Hessian

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201. Wilson–Majorana C14,
C18 at D02 and E10. Human operator Li Botao. OpenAI Codex
GPT-6 /root, 23 December 2026 UTC.
Keep [the family, actions and averaged lifts](wilson_force_target_dec23.md)
and [the notation of the row estimate](wilson_force_rows_dec23.md).
At the common physical scale the following bounds
distinguish the two terms of a second gauge equation.
For fixed orders and support and the same constants
convention as in [lines (1)](wilson_force_lines_dec23.md),
$$
 \boxed{\begin{aligned}
 \mathcal A_s\big(H[(L_2 S)K]\big)
           &\le C\beta^D b^{-2}\|\Phi\|_\infty ,\\
 \mathcal A_s\big(H[((L_1 S)(L_2 S)-L_1L_2 S)K]\big)
           &\le C\beta^D b^{-2}\|\Phi\|_\infty .                    \tag{1}
 \end{aligned}}
$$
The first bound works on either summand of $S$,
including with a bounded bond profile in $L_2$.
The same choice for the inner occurrence of $S$
is possible on both sides of the difference in
the second line. The outer action derivative in
the product always uses the full action.

## 1. One free adjoint color

Take $r=1$ in lines §§1–4. If an equation has
hit a force bilinear, $t=1$ and $q=1$ or $2$.
For $q=1$ a nonzero reading needs an odd number
of free ordinary rows since $k+l$ is even.
This gives an additional half power in lines (2),
which together with the contact pays two powers
of $1/b$. If $q=2$ the contacts suffice. Now
let $q=0$. A nonzero ordinary surplus has even
degree and gives the additional power. A clover
outside a two-cycle does so as well.

With only two-cycles left apply the exclusions
and vertical Haar averages of
[force contacts §2](wilson_force_contacts_dec23.md).
More explicitly one may omit a clover near any
cell face or distinct cycles with a common spatial
line by the extra factor $C\beta^D/b$ in the
clover count, retaining the single-force cost
$C\beta^D/b$ of lines §3. At the **remaining**
positions allow all $b$ choices of the force
index. The errors in the vertical Haar averages
are still negligible since all selected segments
are far from that force edge. This avoids any
position selection tied to the deleted prefixes.
Single clovers on a vertical line vanish. Each
paired clover leaves an invariant scalar dot on
an interior line. Every equation is already matched
to an ordinary row and contributes only its fixed
contact. The only open color in the integrated
polynomial is therefore the adjoint at the initial
vertex of the force edge $e$.

In a Fourier coefficient with a nonzero label on
any observed edge other than $e$, a long middle
segment on that edge is free after these replacements.
The short local factors of the force can touch a
different grid line only near a grid vertex. The
interior vertical dots use no grid bonds. Use
strips §3 on those edges, including the exterior
sum of lines §2, and the single-bond estimate if
needed on $e$ itself. This part is smaller than
every inverse power of $N$ after all counts.

If the only nonzero label is on $e$, rotate the
terminal vertex of $e$. It is distinct from the
initial vertex. This averages the terminal matrix
against a nontrivial irreducible representation
on the right and gives zero. In fact the force
covector transported to the initial vertex is
invariant under this rotation, including when
the selected hop ends there. The remaining
scalars are invariant by the local gauge symmetry
of the full signed integral. If all labels are
zero instead, rotate the **initial** vertex.
The remaining single adjoint has no invariant
vector. These statements also hold for the two
separate pieces of the action and at fixed bond
index. This proves the first line of (1).

## 2. Two differentiations

Apply [rows (4)](wilson_force_rows_dec23.md)
to the insertion $(L_2 S)K$ instead of $K$.
The exact identity is
$$
 H[((L_1S)(L_2S)-L_1L_2S)K]
        = H[(L_2 S)L_1 K]-X_1 H[(L_2 S)K].                          \tag{2}
$$
The first term on the right has (1) by rows (1)
with $r=1$. The second has it by §1 using $s+2$
before taking the terminal derivative. In particular
the ordered term includes the derivative of every
prefix. There is no commutativity assumption,
including when both directions are on one edge.

Combining with [force contacts (1)](wilson_force_contacts_dec23.md)
gives for the **full** action, with $L_i=L_{e_i}(v_i)$,
$$
 \mathcal A_s\left(
    H[(L_1L_2 S)K]
       - \frac{6\,\mathbf1_{e_1=e_2}(v_1,v_2)}{bg^2}
                   \mathcal J(\Phi)\right)
             \le o((bg^2)^{-1})\mathcal T(\Phi).                    \tag{3}
$$
Here $(v_1,v_2)=-2\operatorname{tr}_{\mathbf2}(v_1v_2)$.
Indeed $\beta^D b^{-2} b g^2=4\beta^{D-1}/b\to0$.
Thus the product and Hessian separately have the
same leading contact, while their difference is
smaller by (1). All estimates survive division
by the vacuum density in the same Fourier algebra.
The limit uses physical terminal edges and does
not assert a local spacetime identity on the full
current algebra.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
