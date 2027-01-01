# A local inequality from periodic spin to all four thermal signs

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. The inequality here holds at finite
resolution in the paired comparison integral. It can be used without
dividing by a vacuum on **any** of the spin structures. We give its
application to the condensate in [Periodic testing](periodic-testing.md).

## 1. Four cuts

On the same even torus with periodic gauge links, write $a$ for an
antiperiodic spin direction and $p$ for a periodic one. For
$\sigma\in\{a,p\}^4$ take
\[
 D_\sigma(F)=e^{-u}\int d\mu_\beta(U)
 \langle\Omega_+, A(F)e^{mB}\Gamma(e^{tH_\sigma(U)})\mathcal P\rangle .
\]
Use [Plane (1)–(6)](../overlap_adjoint_20261205/overlap_gram_plane_dec25.md)
including its physical order, with the same real $m,u$, $t\ge0$ and
$\beta\ge0$ on every side. Here $u$ is a compensator, and $t$ is
the preparation time. Use the compact positive-type plaquette
weight there. Set $A=aaaa$, $T=pppp$ as spin subscripts.
This $A$ denotes the antiperiodic torus of the **same** period.
No change in gauge action will be used.

For each axis choose two opposite parallel link planes. Their
complement on the sites consists of sixteen cells. In each cell
$c$ take a homogeneous, gauge invariant polynomial $F_c$ of
either parity, with bounded coefficients depending on the
internal links. A sum is allowed in each cell. Include all
stencil arguments. A missing word is the unit. Use any fixed
order between cells. Then
\[
       \boxed{\quad
       |D_T(\prod_c F_c)|^{16}
                 \le \prod_c D_A(\mathcal D_c F_c).
          \quad}                                                     \tag{1}
\]
The sixteen numbers on the right are real and nonnegative.
The word $\mathcal D_c F_c$ fills the torus with sixteen
reflections of that **one** cell, counting the original.
Here and below a reflection conjugates coefficients, transforms
the spin and link arguments and reverses field order.

The following rule specifies all signs without choosing
simultaneous spin lifts of commuting coordinate reflections.
Use axes 1 through 4 in order. On each axis put the new minus
sign on the exit plane, and use the plane without the sign
as the entry. On the half containing the current word $W$,
if it is the positive half, replace $W$ by $(\Theta W)W$.
If negative, set $V=\Theta^{-1}W$ on the positive half and
replace $W$ by $(\Theta V)V$. Here $\Theta$ is the physical
reflection on that axis in these representatives. The new word
lies in the same untouched halves as before. Keep the order
formed at each step. At the end this produces $\mathcal D_c F_c$.
If $F_c=1$ the result is 1.

**Proof.** Keep the other three signs, denoted by a star.
On one axis the mixed Gram identity is
\[
 D_{p*}((\Theta V)W)
    =e^{-u}\lim_{j\to\infty}
       \sum_{\alpha,\gamma}(-1)^{|\gamma|}
           \langle K_j[V]_{\alpha\gamma},K_j[W]_{\alpha\gamma}\rangle .
                                                                    \tag{2}
\]
In the notation of Plane §3, $\alpha,\gamma$ are entry and
exit strings, and $|\gamma|$ counts occupied exit channels.
The $K_j$ are exactly the half integrals for $a*$.
Indeed the exit hopping term in Plane (5) changes from
$+C_1$ to $-C_1$ in the Trotter product. This attaches a minus
only to a chosen exit channel. The other spin signs are real,
common to the two interiors, and do not affect the adjoint
relation on the interiors. Neither the crossing gauge weight
nor the assignment of the insertions changes. For an odd word
on each side the two half parities after crossing still have to
be even. The factors of $\mathrm i$ for the two initial odd
words are those in Plane (3), and combine with the crossing
factors by its graded multiplication rule. Thus the new sign is
the parity of the **exit** string even for odd insertions. With
opposite parities the value is zero. Permute the axis to time
by a proper signed permutation, carrying all other signs with
it. This proves (2) also for spatial cuts. It extends the empty
test in [Vacuum (7)](../overlap_adjoint_20261205/overlap_vacuum_energy_zero_dec26.md).

Cauchy–Schwarz at each $j$, followed by the limit, gives
\[
    |D_{p*}((\Theta V)W)|^2
       \le D_{a*}((\Theta V)V)\,D_{a*}((\Theta W)W).                  \tag{3}
\]
To iterate, group the cells into the two halves of the next
axis, with their relative order retained. Reordering disjoint
homogeneous factors contributes only a sign. The completed
reflection of a product is the reversed product of its reflected
factors. Thus each new half consists of whole words, one per
remaining cell of the lower dimensional partition. No term of
a sum within a single cell is split off. Repeat (3) on the two
branches of the first step, and so on. Each path chooses one
original cell, and the last estimates are the nonnegative Gram
squares in (1). $\square$

An immediate case for a single supported even difference $E$
is
\[
       |D_T(E)|\le D_A(1)^{15/16}\,
                              D_A(\mathcal D_c E)^{1/16}.             \tag{4}
\]
If one of the other cells is occupied by an odd word and the
residual is odd in its own cell, use (1) instead. The charge of
one cell need not be zero. In particular expanding a residual
into the absolute values of its terms **before** (1) can lose
the complete cancellation that the bound is meant to transfer.

## 2. Retained fields

The same argument works for the retained starts of
[Reflection (14) and the support calculation](../overlap_adjoint_20261205/overlap_schedule_reflection_dec26.md).
Use common planes of the hierarchy, initially fixed, and use
the same real comparison parameters, including the wave,
on every spin structure. The word pulled to the fine torus
must be supported in its cell. This holds for separated fields
on compact sets in its interior for sufficiently late retained
starts, by the geometric buffer estimate there. In detail use
the buffer on every boundary, take the maximum required width
and keep the whole conditional draw for reads within a cell.
Unused gauge draws integrate to one. At fixed fine links the
conditional averages factor over different cells since the
enlarged dependency sets are disjoint with the independence
margin at each level. The pulled arguments agree under changes
of signs at the cuts since none of their paths meets a cut.
This last assertion concerns the local **insertion**, and does
not require the occupied Wilson projection to have finite range.
The latter enters through the ket in (2).

Use the reflected entire retained prescription in (1).
The signs including subtractions are given by Reflection (14).
In particular a scalar term in the cell stays inside the
polynomial. The phases for raw field contractions are unchanged.
One may use a different system of cuts for each product
estimate. A periodic word in its fixed chart needs no sign
adjustment to do this. If the cells of a product require a
finer placement of cuts, one can also use microscopic link
planes with positive limiting margins and reflect the **pulled
fine polynomials** there. For subsequent estimates in terms of
the usual retained fields use planes preserving their grids,
or separately prove that comparison.

The passage from (1) to an estimate of a massless overlap
correlation requires a comparison of the corresponding densities
or correlations. Bare reflection positivity of the massless
overlap at finite spacing has not been used.

## 3. An independent heat calculation

Run [test_np_reflection.py](test_np_reflection.py) in isolated
Python. Besides the two channel parities, the test uses a free
side-two Wilson heat state, $m=0$, with links fixed at identity.
It checks an inequality for the **uncompensated** values.
On each chosen plus or minus site insert the pair of that
chirality in each of the three colors, allowing both at one
site. The full filled spin-color volume forms are invariant.
Calculations below are for one color, since the result cubes.

Set $u'=2t$ and put $r=\exp u'$. By the paired eigenbasis
calculation of [Heat §1](../overlap_adjoint_20261205/overlap_gram_heat_dec25.md),
the modulus for occupation set $I$ is the Moore principal
minor of $\exp(u'H)$ on $I$. Indeed the generating skew
matrix is $\exp(u'H)J_{\rm spin}$, and the bra with the
indicated pairs selects the coefficient of that set. On
$T$ the sine symbol vanishes and $H$ has the two blocks
$W,-W$ where $W=3-\sum_\mu X_\mu$ and $X_\mu$ flips the
corresponding bit. With $K=\exp(-u'W)$, plus holes $P$ and
additional minus pairs $M$, the modulus is
\[
                  r^{48}\det K_{P,P}\det K_{M,M}.
\]
This follows by complementary minors in the plus block.
On $A$, $H^2=13$ and its diagonal blocks are $3,-3$. Write
$c=\cosh(\sqrt{13}u')$, $s=\sinh(\sqrt{13}u')/\sqrt{13}$.
The sixteenth roots in (1) per cell with zero, one and two
marks are respectively
\[
                 c+3s,\qquad\sqrt{1+4s^2},\qquad c-3s .
\]
For a single mark the reflections exchange the two
chiralities. Both occupied sets are the same parity class
of sites. The spin-changing hop flips site parity, so its
compression vanishes and the product is
$((c+3s)(c-3s))^8$. For the empty and double cells there
is just one full chiral block.

At $r=2,3,4$ the code compares rational minors to strict
lower estimates of the right side. The lower estimate of
$\log r$ uses the positive inverse hyperbolic tangent series.
The first two factors increase, and the last has positive
derivative at the lower estimate and second derivative equal
to thirteen times itself. Taylor tails for the hyperbolic
functions are bounded by twice the first omitted term. These
checks use the Wilson spin signs in the finite comparison.
They make no assertion about the size of the interacting
massless reading.
