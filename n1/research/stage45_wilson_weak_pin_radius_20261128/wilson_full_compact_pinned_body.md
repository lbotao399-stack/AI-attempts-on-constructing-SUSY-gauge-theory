# Global positive scalar output of the original first Wilson step

Use the original Wilson action, unit Majorana pin and actual
normalized averaged compact gauge kernel. Fix retained links
\(V\) anywhere in the real compact configuration space,
with thermal fine Majorana boundary conditions. Set the
retained field and external sources to zero to evaluate the
scalar coefficient \(\rho_1(V,0,0)\) of the exact blocked
density. There are constants independent of volume,
holonomy, small coupling \(g\), and small signed bare mass
\(m\), such that
\[
 e^{-C V_c-C S_W(V)/g^2}
 \ \le\
 \frac{\rho_1(V,0,0)}
      {\,3^{-6V_c}k_t^{4V_c}g^{732V_c}\,}
 \ \le\
 e^{C V_c-c S_W(V)/g^2},                                    \tag{1}
\]
where \(V_c\) is the number of retained cells,
\(t=4\kappa/g^2\) with the actual fixed kernel stiffness, and
\(k_t=e^t/Z(t)\). The normalization \(Z(t)\) is the exact
one-link Haar integral of the [original kernel][kernel].
This is the same conditional density with the full fine
Majorana integral. The statement concerns its scalar
coefficient with the original pin present. The microscopic
Boltzmann input retains its exact bare normalization, with no
additional division by the unpinned thermal partition.

## Complete compact Pfaffian and the gauge penalty

The original finite cell Poincaré comparison gives
\(\operatorname{Re}(D_W(U,m)+Q_U^\dagger Q_U)\ge\gamma I\)
for a fixed \(\gamma>0\), on every real compact fine field
at sufficiently small \(|m|\). This is the accretive
reference used in the [actual compact inverse][inverse].
Its full operator norm is bounded by \(C\). The charge
matrix is unitary in the fixed canonical convention.
Thus the original pinned Pfaffian divided by the constant
charge Pfaffian has magnitude between \(\gamma^{6V_f}\)
and \(C^{6V_f}\), by the determinant identity and singular
values, where \(V_f=81V_c\).
It is real in the original adjoint Majorana convention.
The mass and link domain is connected, the ratio has no
zeros there, and its sign at identity is the positive one
obtained by interpolation to positive mass. On this
interpolation the pinned accretivity persists. Therefore
the whole fine scalar factor is positive, between
\(e^{-C V_c}\) and \(e^{C V_c}\), exclusive of the exact
unit-pin factor \(3^{-6V_c}\). No estimate on the
unpinned physical Pfaffian is used.

For an original retained link let \(q\) be the quaternion
average of its 81 path transports, \(a=|q|\le1\).
Its exact density at retained unit quaternion \(v\) is
\[
 K_t(v,q)=\frac{e^{t\,v\cdot q}}{Z(ta)} .
\]
The elementary defining integral gives \(0\le(\log Z)'(s)\le1\)
for \(s\ge0\). The lower bound follows by pairing \(v_0\) and
\(-v_0\) in its derivative, and the upper bound follows from
the support \(|v_0|\le1\). Therefore
\[
 e^{-t(1-v\cdot q)}
 \le\frac{K_t(v,q)}{k_t}
 \le e^{-t(a-v\cdot q)} .
 \tag{2}
\]
This uses \(0\le\log Z(t)-\log Z(ta)\le t(1-a)\) and
includes \(q=0\) without a choice of direction. Both
original kernel denominators are retained.

## Uniform rough-field comparison in the original coordinates

Let \(s^2=\sum_p\|I-U_p\|^2\) on fine faces, using the
fundamental quaternion chord. Use the original rooted cells
matched to the 81 path offsets. In their forest take fine
principal angles \(u\) about the staircase
\(E(V)\). The comparison between each original averaged
path and the thin path \(T_e\) uses a fixed finite face
filling in one block collar. Real unitary telescoping
and the fixed incidence bound yield
\[
                   \sum_e|q_e-T_e|^2\le C s^2.
\]
For every quaternion average \(q\),
\(|v-q|^2=(1-a)^2+2(a-v\cdot q)\), and
\(1-a\le|q-T_e|\). Hence
\[
 \sum_e|V_e-T_e|^2\le
                C\left[s^2+\sum_e(a_e-V_e\cdot q_e)\right].
 \tag{3}
\]
This argument does not need an averaged path projection
on the rough field.

Every internal fine nonforest link is compared to
identity by filling its original root--link cycle.
Every crossing fine link is compared to the corresponding
thin transporter using its two rooted paths and a fixed
number of elementary faces. At the staircase that link
equals the corresponding retained link. Equation (3)
therefore bounds the sum of fine relative chord squares.
Principal angles on the whole ball of radius \(2\pi\) are
bounded by a fixed multiple of their fundamental chord.
The thin \(3\)-by-\(3\) rectangles are actual products of
finitely many fine faces up to their path transports, so
(3) also bounds the retained face chord squares after
telescoping their four edges. These two comparisons give
\[
 \|u\|_2^2+S_W(V)
 \le C\left[s^2+\sum_e(a_e-V_e\cdot q_e)\right].              \tag{4}
\]
Every path and its filling has bounded size in the W5
geometry and the same finite incidences on the cover,
so (4) is uniform on all compatible periods. The fine
Wilson action compares to \(s^2\) by its exact quaternion
formula. Multiply (2) and the fine action weight, then
use (4) and the full pinned Pfaffian upper bound. A
Gaussian upper integral over the original nonforest
Haar coordinates pays \(C g^3\) per link. This proves
the upper estimate in (1).

For the lower estimate restrict each principal
nonforest angle to its ball of radius \(g\). At the
staircase all 81 paths of a retained edge equal the
original \(V_e\). Their relative perturbation is bounded
by \(Cg\), uniformly on that product of balls even
for rough retained links. For this domain
\[
 1-V_e\cdot q_e
         =\frac1{162}\sum_{\rm paths}|V_e-P|^2\le Cg^2 .
\]
The staircase fine faces are identity or copies of
retained faces, with bounded multiplicity. On the product
of fine balls their summed action is at most
\(C(S_W(V)+g^2V_c)\) by unitary telescoping. Each of the
244 independent fine Haar coordinates per cell has
mass at least \(c g^3\) in its ball. Combining the lower bound
in (2) with the positive pinned Pfaffian lower bound proves
the lower estimate in (1) with the original normalization.

## Uniform local holomorphy on rough retained bases

An additional bound holds on the actual coarse analytic
coefficients with a fixed total mark size. Use the unshifted
fine variables to evaluate the original compact integral,
so neither the fine Wilson action nor the unit-pin scalar
factor depends on \(V\). Change retained links
\(V_e\) to \(V_e(z)=V_e\exp(i z_e\cdot\sigma/2)\).
The exact normalized original kernel denominators are
independent of \(V\). Thus
\[
 \frac{\rho_1(V(z),0,0)}{\rho_1(V,0,0)}
 =\mathbb E^{\,\rm pin}_{V}\!
       \left[\exp\left(
       t\sum_e\tfrac12\operatorname{tr}
                       [(V_e(z)^{-1}-V_e^{-1})q_e]
                          \right)\right],                  \tag{5}
\]
where \(q_e\) also denotes its quaternion matrix and
the expectation is the actual conditional compact law
weighted by the positive pinned scalar factor. The same
formula with the exact completed Gaussian polynomial
inserted gives every retained and original-source
coefficient. The trace in (5) is the holomorphic trace
in the original group expression.

For independent Pauli marks of radii \(r_{e,a}\), put
\(R=\sum_{e,a}r_{e,a}\). The full coefficient mass of the
exponent in (5) is at most \(C tR e^{CR}\) since
\(\|q_e\|\le1\). Its scalar constant is zero. If
\(R\le c/t\), the coefficient mass of the ratio minus
one is at most \(1/2\). This proves nonvanishing and
a convergent complete local Taylor logarithm, uniformly
over all real retained fields, with \(c>0\) independent
of volume. The coefficient proof uses the actual Haar
integral of a pointwise bounded analytic norm under a
positive probability. For a fixed finite family of marks
the radius per mark is therefore of order \(g^2\).
This conclusion is an \(\ell^1\) budget on all marks;
a fixed mark of this size at every retained link is a
different estimate.

In particular the positive real body passes the
nonvanishing part of the [global scalar test][interface]
at every retained field, and (1) gives its coarse
extensive two-sided estimate with a \(g^{-2}\) action
allowance. That condition alone cannot furnish the
rooted analytic decomposition or the sharp rare-field
constant of the next-input class. Integrating the retained
fermion again to obtain the physical signed partition
also requires a separate normalization argument.

[kernel]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1393f147044ca7e3357b55e805cbdd4beca172c6/n1/research/stage35_followup_20261124/kernel_normalization/exact_normalization.md
[inverse]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1393f147044ca7e3357b55e805cbdd4beca172c6/n1/research/stage40_connected_20261124/extraction/global_compact_majorana_atoms.md
[interface]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1393f147044ca7e3357b55e805cbdd4beca172c6/n1/research/stage45_interface_20261124/background/exact_next_input_bounds.md
