# An exact unrestricted Haar coefficient of the signed transported-curvature remainder

Original Wilson–Majorana BV/QME lane. This is an exact connected
Taylor sector of the fully integrated original coefficient, not
a fixed-pin or conditional integration and not an evaluation of
the whole at \(\beta_N=4\log N\). No change of score is claimed.

Keep all links, clovers, oriented Pfaffian, temporal seam and
independent histories. Only for coefficient extraction, give original
plaquettes formal separate strengths \(b_P\), so their weights are
\(e^{b_P(q_P-1)}\) with \(q_P=\frac12\operatorname{tr}U_P\).
The physical action is recovered by setting the strengths equal
to \(\beta\). The two independent integrated factors can first
have distinct formal strength labels; physically they use the
same \(N,m,\beta\). All exterior Haar integrations remain part
of the coefficient. The computed multivariate coefficient contributes one summand
to the diagonal original coupling coefficient; other sectors can
cancel it. No diagonal coefficient is inferred in this note.

## 1. Original transported-curvature coefficient

Write \(M=m+4,\ p_0=6N^4,\ t=N/3,\ u=t-1\), so \(u\ge11\).
Let \(E_X(l),B_X(l)\) be the original complete electric and
magnetic pure-gauge straight-temporal-line coefficients in
history \(X=A,B\), as in [the full coefficient theorem][anchor].
In that theorem the adjacent slice \(u\) contributes maximal
degree to the centered derivative; the longer opposite thermal
arc and later slice only enter lower degrees. Their absence from
this *one coefficient* is from exact length counting, not an
approximation of the physical correlator.

Let hats mean the original oriented polynomial amplitudes and
put \(\widehat D_X=\partial_0^c\widehat c_{1,X}\),
\(\widehat G_X=-\partial_0^c\widehat c_{2,X}\),
\(\widehat\phi_{i,X}=\widehat{\ell_i(\mathcal G^\Phi_X)}\).
Use the exact original transported-curvature recurrence, whose full
EOM contact is accounted for by [the disjoint-source identity][inside].
The target contribution in the independent-history order is
\(\widehat I_{AB}=\widehat D_A\widehat\phi_{1,B}
+\widehat G_A\widehat\phi_{2,B}\); at equal action strengths this is
the physical \(Z_N^2 I\). At \(M^{p_0-t}\) the first factors have
coefficients \(\widehat D_A=-E_A(u)-B_A(u)\) and
\(\widehat G_A=B_A(u)-E_A(u)\). The recurrence determines the
same coefficients of the second factors:
\[
 \widehat\phi_{1,B}:\ 2[E_B(u)+B_B(u)-E_B(t)-B_B(t)],
\quad
 \widehat\phi_{2,B}:\ 2[B_B(u)-E_B(u)-B_B(t)+E_B(t)].
\]
Indeed the term \((1+m)\widehat c_i=(M-3)\widehat c_i\) uses
the leading coefficient of \(c_i(t)\), while the mean and the
first derivative use \(c_i(u)/2\) with their original signs.
This determines the leading possible coefficient of the original
remainder without dividing by any background Dirac determinant:
\[
[M^{\,2p_0-2t}]\widehat I_{AB}
=4\{B_A(u)[E_B(t)-E_B(u)]
        +E_A(u)[B_B(t)-B_B(u)]\}.                         \tag{1}
\]

## 2. Connected slab spheres in the completely integrated law

Choose the unit spatial square in a positive spatial \((i,j)\)
plane with the temporal line at one corner. Its prism from time
0 to time \(u\) has \(4u\) vertical plaquettes and two spatial caps.
It embeds as an ordinary cellulated 2-sphere without wrapping at
every stated cutoff. Denote the product of formal strengths of
the \(4u\) vertical faces by \(m_{\rm mag}\). Define \(m_{\rm ele}\)
as the product of the strengths of both caps and all vertical
faces except the first and last vertical faces on the positive
\(i\) edge at the marked corner. Both monomials have exactly
\(4u\) distinct plaquette variables of degree one.

For \([m_{\rm mag}]\,B(u)\), the original magnetic clover leaves
at the two ends supply the two missing spatial caps. For
\([m_{\rm ele}]\,E(u)\), the original electric clover leaves
supply the two missing vertical faces: the forward temporal
leaf at time 0, and the backward temporal leaf at time \(u\),
both based at the same corner after transporting the original
temporal links. Both leaves have the positive \((0,i)\)
orientation. The full complete-source sums in these two
coefficients reduce to these exact pairs by center parity:

* The adjoint temporal line is center invariant, whereas a
  fundamental plaquette scalar or any of its three vector
  coefficients picks up the plaquette center sign. Every
  contributing mod-two face set must be a closed surface.
* A marked leaf outside the prism boundary has an edge not
  in that boundary. At the two disjoint end times this edge
  cannot be canceled by the other marked leaf. Such terms
  vanish individually.
* Within the prism boundary, any closed mod-two face set
  is either empty or the entire sphere, since neighboring faces
  across each edge must have equal inclusion. The entire sphere
  requires both indicated missing marked faces and every
  selected scalar face. It gives the connected term computed below.
* In the expansion of the selected \(q_P-1\) factors, the only
  possible empty-set exception is when both marked faces coincide
  with retained scalar faces and every other factor supplies
  its constant. This cannot occur for \(B(u)\) with two caps
  omitted. When it occurs for electric leaves on a vertical
  side, the two end plaquettes are disjoint. Fix the open
  temporal trees as below; each vector times its scalar
  now integrates to zero independently by Haar conjugation
  (equivalently by the fundamental mixed second moment).
  Thus this exception is zero. No proper subface term contributes.

Similarly \([m_{\rm mag}] E(u)=0\): the missing caps cannot
be supplied by electric leaves; the possible empty-set
exception vanishes. Also \([m_{\rm ele}]E(t)=0\) for
\(t=u+1\), since no leaf based at that sink can supply the
last omitted prism face at time interval \([u-1,u]\); its
new outside edge cannot cancel. These zero claims keep the
full clover, including leaves pointing away from the prism.

Fix only the open temporal trees at the four spatial corners,
by the original gauge invariance and Haar measure. The adjoint
line becomes identity and all spatial edge variables in each
slice remain independent normalized Haar (multiply each
on its left and right by the fixed time-dependent gauge
changes). No Polyakov link is gauge fixed on a closed cycle.
Unused links integrate to 1 in the chosen sector; their
weights and contributions to other sectors are unchanged.

Orient the four square edges cyclically from the line
corner and call their variables \(X_e(k)\); inverting an edge
to orient the square preserves Haar. The vertical scalar along
an edge is \(q(YX^{-1})\). In the electric sector the two
selected vector factors are the \(a\)-coordinate \(v_a(YX^{-1})\)
on the same first square edge, at the first and last steps.
Use \(U=q(U)I+\sum_a v_a(U)e_a\), \(e_a=-i\sigma_a\).
One original clover leaf contributes \(v_a/2\) in the
\(T_a=e_a/2\) coefficients. Since Haar gives zero mixed and
\(1/4\) equal coordinate second moments,
\[
  \int Yq(YX^{-1})\,dY = X/4,\qquad
  \int Yv_a(YX^{-1})\,dY = e_a X/4 .
\]
The square cap is multilinear in its four oriented variables.
Applying these exact kernels on the four chains, each step
costs \(1/4\) in either sector. The two electric kernels act on
the same edge and multiply it by \(e_a^2=-I\);
sum the complete color index to get a factor \(-3\).
The product of four Haar edge variables at the bottom is Haar,
so the exact magnetic cap norm has integral \(3/4\), and
the squared scalar electric boundary cap has integral \(1/4\).
The two clover leaf coefficients contribute \(1/4\). Hence
\[
 [m_{\rm mag}]B(u)=\frac3{16}4^{-4u},\qquad
 [m_{\rm ele}]E(u)=-\frac3{16}4^{-4u}.                    \tag{2}
\]
These are integrals of the entire chosen Taylor monomials
on unrestricted links, including both endpoint traces, not
selected fixed-link matrix elements.

## 3. Original signed coefficient, exact replay and limit of scope

Use \(m_{\rm mag}\) in history A and \(m_{\rm ele}\) in history B
of (1). Their variables are separate, as are the original
fermion and gauge integrations. Equations (1)–(2) give
\[
 \boxed{[m_{{\rm mag},A}m_{{\rm ele},B}M^{2p_0-2t}]
             \widehat I_{AB}=\frac9{64}4^{-8u}.}
\]
At the first required cutoff \(N=36,t=12\) this is \(9/2^{182}\).
This is a connected nonzero coefficient with the sign opposite
to an attempt to force the insertion nonpositive term by term.
It is not a sign of the sum after identifying the formal
strengths, nor does a high mass coefficient compare the physical
negative mass to the exact same-current Wronskian. In particular
it supplies no B08.3.3 score increment.

The independent arithmetic replay uses the exact eight-axis
quaternion degree-two integration rule. Quadratic degree in
each remaining spatial-edge variable suffices, because each
is touched only by its two neighboring face/mark factors or
by one such factor and one cap. The script checks 32 convolution
identities, 4,096 cap products and 729 signed recurrence algebra
controls. It runs as `python -I -B check_connected_remainder_tubes.py`.

[anchor]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9942eea8a4cdf52620a997b54ae41ccb4e47ddd1/n1/research/cliff40_20261126/15/b08_physical_conditioning_20261128/inputs/absolute_original_determinant_anchor.md
[inside]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9942eea8a4cdf52620a997b54ae41ccb4e47ddd1/n1/research/cliff40_20261126/15/b08_bv_signed_overlap_20261201/source/complete_inside_clover_source_identity.md


