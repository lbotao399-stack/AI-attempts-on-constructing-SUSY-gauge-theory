# The nonperturbative charge on a chiral source and one current

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Same selection, input tree and conditional hypotheses as
[Marginal mass](marginal-mass.md). Independent review pending.

Use the unreflected convention $q=\bar{\mathsf Q}_-$ of
[Curl §1](../overlap_adjoint_20261205/overlap_curl_identity_dec27.md).
The other dotted component follows by rotation. Reflect the result
for the other chirality. Work in an open box $B$, and put any fixed
separated words of local fields outside its closure, with a margin.
These exterior fields need not be closed or chiral. All orders below
are fixed before either regulator limit.

## 1. One vacuum calibration for operator insertions

Use the fine chiral mark $Z_N(f)=z_N\mathsf M_+(f)$ in the field
order convention of [Chiral contacts §3](chiral-contacts.md).
Let $J_N(g)$ denote **one** calibrated linear current in the span
of the dotted supercurrent, with all its indices contracted against
a smooth test $g$. Use the single-column lift, including mixing,
of the common schedule for the same physical current as in
[Pair contact §1](../overlap_adjoint_20261205/overlap_schedule_pair_contact_dec27.md).
This is an insertion of the current, not a bare change of links.
Denote the continuum current with that test by $J(g)$. Use a fixed
real zero-integral test $h\ne0$ and the number $c=A_1(h)/D(h)$ of
Marginal mass. Then the following two lattice sequences have limits
beside every such exterior word:
\[
 \begin{aligned}
  e^{-ct^2D(f)} \exp(tZ_N(f))
          &\longrightarrow T^*\exp(t\varphi(f)),\\
  e^{-ct^2D(f)} J_N(g)\exp(tZ_N(f))
          &\longrightarrow T^*\big(J(g)\exp(t\varphi(f))\big).
 \end{aligned}                                                        \tag{1}
\]
Use the original microscopic products, including their centered
convention on repeated arguments, and the original massless vacuum
denominator. Read the separate scalar $c$ using that denominator as
well. In (1) use all index sectors for the whole word. The restriction
to $\nu=4k$ in a pure vacuum coefficient does not restrict a coefficient
beside an external field or a current. For those readings use the
[full signed sum](signed-charge.md).

**Proof.** A set with at least two mass labels has maximal replacement
weight two. A set with one current and $j\ge1$ mass labels has maximal
weight $7/2-j\le5/2$, and is odd. Thus the former can change only by
a scalar and the latter has **no** admissible change. This uses
[Products (2)–(5)](../overlap_adjoint_20261205/overlap_schedule_products_dec26.md)
for the initial arrays and the same bound for the finite change of
prescription to $T^*$. There is no mixed replacement with the
exterior. In particular the current in (1) multiplies exactly the
same scalar exponential as for the vacuum at finite cutoff in
the common prescription. This reasoning is before computing a
divergence.

Formally divide each series of readings by its **pure vacuum**
series, whose constant coefficient is one. This cancels the scalar
exponential identically and commutes with the limits of the completed
words coefficient by coefficient. The finite scalar change to $T^*$
cancels in the same way. Multiply by the calibrated pure vacuum
series, which tends to the $T^*$ vacuum series by Marginal mass (1).
This proves (1). In particular no small discrepancy in a scalar
counterterm has been multiplied by an uncontrolled bare moment.
Polarization holds for arbitrary smooth profiles in $B$.

## 2. A fixed component moves a chiral mark in all four directions

There are four constant linear combinations $D_\mu$ of the dotted
current components such that, in the prescription of (1),
\[
 \begin{aligned}
  q\,T^*\Big(\prod_j\varphi(f_j)\Big)&=0,\\
  q\,T^*\Big(D_\mu(g)\prod_j\varphi(f_j)\Big)
       &=-T^*\Big(\varphi(\partial_\mu g)\prod_j\varphi(f_j)\Big).
 \end{aligned}                                                        \tag{2}
\]
Here $q$ is the flux around the whole interior insertion. We use
the sign in which a point derivative acts on the test by minus
its derivative. The $D_\mu$ can be complex. The normalizations
are fixed by the physical translation coefficient $\mathfrak c$
and the anomaly coefficient $\bar r$.

Indeed use the basis $p_\beta=\partial_{\beta+}$,
$d_\beta=\partial_{\beta-}$ of Curl. In the $p_\beta$ directions
take
\[
       D_{p_\beta}
         =\frac{3\bar J_{\beta++}}
                     {2\bar r\,\mathfrak c\,\epsilon_{-+}},
       \qquad
       D_{d_\beta}=\frac{\Lambda_\beta}{\mathfrak c}.
\]
In the second formula $\Lambda_\beta$ denotes the antisymmetric
dotted component divided by $\bar r\epsilon_{\dot\alpha\dot\beta}$,
in the convention of [Algebra (17), (33)](../overlap_adjoint_20261205/overlap_supercharge_algebra_dec25.md).
These formulas follow directly by taking respectively the $++$
component and the antisymmetric component of the contact
\[
 \bar{\mathsf q}_{\dot\gamma}\bar J_{\beta\dot\beta\dot\alpha}
 =\frac{2\bar r\,\mathfrak c}3
   (\epsilon_{\dot\alpha\dot\beta}\partial_{\beta\dot\gamma}
     +\epsilon_{\dot\gamma\dot\beta}\partial_{\beta\dot\alpha})\varphi .
\]
For use inside (2) one must take the zero exterior symbol of
[Pair contact (4), Theorems 2–3](../overlap_adjoint_20261205/overlap_schedule_pair_contact_dec27.md).
The single-label derivative is then minus the derivative on the
one indicated profile. There is no additional field at a simultaneous
incidence with any mass label. This is the zero entry for
$\bar J,\bar J,\chi$ in
[Current contacts (13)](../overlap_adjoint_20261205/overlap_current_contacts_dec26.md),
with $\chi=\bar r\varphi$. The term with $\bar\chi$ would matter
for the opposite choice. All other multi-label incidences here
vanish by the list in that theorem. Numerical terms are absent at
zero vacuum energy. This proves (2) through all partial diagonals.
It is also the combined physical variation of Pair contact Theorem 4
after the specified scheme changes. That comparison uses its full
modified row and subtractions, not the action of a link derivative
on the displayed bare source alone.
## 3. Charge before and after the scalar subtraction

For $f_1,f_0$ in $B$ with the same integral choose $g_\mu$ in $B$
with $f_1-f_0=\sum_\mu\partial_\mu g_\mu$. For an explicit choice
put $h_0=f_1-f_0$. Let $h_j$ be obtained from $h_{j-1}$ by integrating
out coordinate $j$ and putting in its place a fixed compact unit
bump in that interval. Take $g_j$ to be the indefinite integral
in that coordinate from the left endpoint of $h_{j-1}-h_j$.
It vanishes near both endpoints and $h_4=0$. With
$f_s=(1-s)f_0+sf_1$, write $D(g)=\sum_\mu D_\mu(g_\mu)$ here,
reserving $D(f)=\int f^2$ for scalar arguments. Equation (2) gives
\[
 T^*e^{t\varphi(f_1)}-T^*e^{t\varphi(f_0)}
       =-q\,t\int_0^1 T^*\big(D(g)e^{t\varphi(f_s)}\big)\,ds .        \tag{3}
\]
In particular the **same** charge component suffices for an arbitrary
change of shape at fixed integral. Polarization also moves any one
mark in an otherwise fixed list, through the other marks.

There is a corresponding bare diagnostic for the charge row. Write
$\delta=\sum_\mu\partial_\mu g_\mu$ and
$E_N(f)=e^{-ct^2D(f)}\exp(tZ_N(f))$. Use $q_{\rm shell}$ for the
normalized current on a fixed smooth enclosing shell between $B$
and the exterior. For the lift $D_N(g)$ in (1),
\[
 q_{\rm shell}\big(D_N(g)E_N(f)\big)
       +\Big(Z_N(\delta)-2ct\int f\delta\Big)E_N(f)
                          \longrightarrow 0 .                       \tag{4}
\]
This is an equality of readings, not an assertion that $q_{\rm shell}$
is square zero on the finite lattice. Indeed the first term is
evaluated with the shell as an extra separated test of (1).
Differentiate (1) on its first line in direction $\delta$ and divide
the result by $t$, then apply (2). This proves (4) and fixes the sign
and the factor two. Polarization of the finite coefficients justifies
the differentiation even when $c$ diverges. In particular at order
one, with $f=\delta=h$, the scalar on the second term is exactly
$2 A_1(h)$, in the signed $\nu=4$ integral for this calibration.

## 4. Meaning on the reconstructed space

For profiles strictly in the positive time half-space, (2)–(3)
are identities on vectors for the closed charge. The vectors of
the completed words exist by the positive form for completed
products and the finite local changes of prescription. Translating
the whole configuration toward the plane by a small fixed amount
still gives such a vector. Thus the original vector lies in the
range of $e^{-\eta H}$ for some $\eta>0$ and belongs to the common
smooth domain. Pair against reflected separated words. The outer
Ward identity moves the charge to those words with the adjoint
rule of [Symmetry Theorem 4](../overlap_adjoint_20261205/overlap_schedule_symmetry_dec26.md).
This gives the claimed vector equation by density and
[Operators Theorem 4](../overlap_adjoint_20261205/overlap_schedule_operators_dec26.md).
Equivalently one may test the adjoint on its separated core.
No inverse Hamiltonian and no spectral gap are required.

The two input families in (1) are a proper subspace of composite
operators. With two interior currents, or a current and an opposite
mass mark, this argument no longer removes all field contacts. The
[resolved powers](resolved-powers.md) give explicit primitives on
the first of these two families.
