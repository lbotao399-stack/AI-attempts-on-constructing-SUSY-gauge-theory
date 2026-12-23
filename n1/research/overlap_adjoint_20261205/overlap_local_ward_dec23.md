# First overlap Ward variation with physical polynomial and current insertions

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205. Adjoint overlap E12 and E13 at E07
and D03. Li Botao, operator. OpenAI Codex GPT-6 /root, 23 December
2026 UTC. Use the [common test prescription and estimate (2)](overlap_local_breaking_dec23.md)
at **ac962c15f0eb4c199118cf325047e2691dcb0c9e**.

Let $O$ be its ordered spectator product, with all subtractions,
transported equations, products of (1) of
[local products](overlap_local_products_dec23.md), including any
fixed number of original currents, and smooth terminal multiplier
$h(W)$. Let $k$ be the equation count and $Q$ the other gluino
count in the spectator list before any removals. Append either
$a^{-1/2}B/g$ or $a^{1/2}S_\mu/g$ in the extra argument after
these fields. Write $H_{B|O},H_{S|O}$ for the resulting exact
readings with only the spectator operations. Write $H_B,H_S$
for those including every operation for the extra field, and
$$
                \Delta_B=H_{B|O}-H_B,\qquad
                \Delta_S=H_{S|O}-H_S .
$$
Each difference is the negative sum of the new slot operations
with an edge incident to the extra field, plus the removed
triple terms with all slot operations in the breaking case.
All are local corrections in the sense of the breaking note.
In particular the **unmodified** kernel on the $H_{B|O}$ side
is the one in the exact Ward variation.

With the original odd derivation, left parameter, commuting
spinor $\xi$ and antiperiodic extension of
[the full variation](overlap_edge_ward_dec23.md), one has
$$
 \boxed{\begin{aligned}
 &(-1)^{k+Q}a^{-1/2}\langle Q_\xi O\rangle_m
       -\Delta_B[\xi^TC]
       +\Delta_S[(\partial^{c\mu}\xi/a)^TC]\\
 &\quad=H_B[\xi^TC]-H_S[(\partial^{c\mu}\xi/a)^TC]\\
 &\quad=-\left(\int h\,dg\right)
             \mathcal J_{\rm loc+S}[(\partial^\mu\xi)^TC]+o(1).
 \end{aligned}}                                                     \tag{1}
$$
The first equality is exact. The additional spinor row test
is indicated in brackets, $\partial^c$ is the central difference
in fine steps and the index $\mu$ contracts the current by the
Euclidean metric. The limiting tensor is precisely local products
§2 with the current appended, each mixed entry negative. It
requires $k=Q+1$ for a nonzero term.

In fact apply [Ward (13)–(20)](ward20_current_and_defect.md)
to the entire $O$. The full variation acts on both original
link orientations in every path, the four clover leaves, the
singlet fields, each hopping matrix and equation correction
and the terminal test with its exterior sign. In the polynomial
[P of extension (1)](overlap_current_products_extension_dec23.md)
write the truncated kernel as $Q_{\rm pol}$ here. Each link
change acts at every ordered occurrence, including in the
adjoint kernel and in the geometric factor by
$$
   Q_\xi(1-Q_{\rm pol}Q_{\rm pol}^\dagger)
       =-(Q_\xi Q_{\rm pol})Q_{\rm pol}^\dagger
          -Q_{\rm pol}(Q_\xi Q_{\rm pol}^\dagger).
$$
Apply this before taking the skew part. The adjoint is
differentiated as its own function of the real link directions.
The kernel in the actual equation and in its correction has
the original untruncated variation with its $1-m$.
The site test jets have zero variation. Each pair removal
preserves $k+Q$ modulo two. Moving the odd action insertion
past $O$ and summing by parts in the new argument first gives
the exact equality with only $H_{B|O}$ and $H_{S|O}$. The
two finite differences above give the first line of (1).

Now apply the breaking estimate (2) and local products (3).
On joint tests take the independent derivative in the new
argument before any contact restriction. The central physical
difference has error bounded by $Ca^2$ times three more
derivatives, by Taylor's formula. The resulting bound is uniform
on the joint unit ball of $C^{M+3}$ with $M$ from the breaking
note and $\|h\|_\infty\le1$. For example use product tests
first and smooth approximation on a larger box. At fixed
sites the spectator jets keep the additional argument fixed.
Only the combination in (1) has this bounded-test extension,
which is defined through the right side for nonsmooth $h$.

For a nonzero test use [extension (6)](overlap_current_products_extension_dec23.md)
with the second current as the appended field. Its spin
component in that formula is tested against
$(\partial^\nu\xi)^TC$ with the overall minus of (1). Use
the disjoint supports there, taking $\xi$ linear along one
axis times a constant spinor on the second box and smoothly
cut off outside. A single assignment and derivative direction
remain. The spin matrices are invertible and the covariances
are positive. Conversely for [the bilinear shift (4)](overlap_local_variation_dec23.md)
the first variation (1) vanishes in the limit since $k=1,Q=2$.
The other variations with the displayed corrections must
therefore balance the nonzero shift.

This is one variation on the specified products. It does not
identify the stress tensor or the separated interacting
transformation, and it does not control the massless vacuum.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
