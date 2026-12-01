# Neighboring-clover resolution of the native magnetic shear descendant

Work with the original signed AP Wilson–Majorana transfer and its original
Gauss projection; reflected norms have denominator \(Z_N\).
The even probe is \(F_0=\sum_y h_y F_{13}(y)\cdot F_{23}(y)\) on one guarded
spatial slice, not the total canonical shear. The double-Ward Gram is
that of the pinned connected-magnetic-stress packet.

## Exact ordered neighbor mark and remainder

Write \(P=q_P I+v_P\cdot T\), where
\(T_aT_b=-\delta_{ab}I+\epsilon_{abc}T_c\). Each oriented leaf
of a clover based at \(y\) is a loop \(P\). If that leaf uses the
link \(e:x\to x+\hat i\) positively, write \(P=A U_e B\); if
negatively, write \(P=A U_e^{-1}B\). Under left link
differentiation by \(\eta\), it changes respectively by
\[
 (\operatorname{Ad}A\eta)P,\qquad
 -(\operatorname{Ad}(AU_e^{-1})\eta)P.
\]
Both prefixes transport from the **left-link endpoint** \(x\) to the
clover base. Denote these transport maps and occurrence signs by
\(R_{P,e}\) and \(\sigma_{P,e}\). The derivative is exactly
\[
 X_e^\eta v_P=\sigma_{P,e}\big(q_P R_{P,e}\eta
                      +(R_{P,e}\eta)\times v_P\big).
\]
The occurrence sign is distinct from any orientation sign in the
chosen clover; the formula differentiates the native loop.

Use the native odd left link parameter from equation (1) of the
connected packet (both gluino endpoints enter with plus sign).
Call \(L_{\xi,h}\) the odd mark after replacing \(q_P\) by one
and dropping the cross term on each differentiated occurrence.
This is a fixed finite sum of terms \(h_y F_{ij}(y)\) paired against
the actual gluino at an endpoint of the differentiated leaf,
transported along the displayed prefix and, for the right endpoint
term, \(U_e\). It is gauge invariant, on the same slice, and retains
each spinor factor and occurrence sign. No derivative of a transport
was omitted: prefixes are the exact strings from the full native
loop derivative. The mark is linear in the displayed clover
factors with exact covariant transports, which are not linearized.

Write \(R_{\xi,h}=d_\xi F_0-L_{\xi,h}\). If \(d_y\) is the maximum
\(\|I-U_p\|\) over the fixed patch containing both clovers at \(y\),
then \(|F_{ij}(y)|\le C d_y\), \(|1-q_P|\le d_y^2/2\), and
\(|v_P|\le d_y\); all conjugations and inverse leaves preserve these
bounds. Each omitted product coefficient is bounded by
\(C g |h_y|\|\xi\|_\infty d_y^2\).
Grouping actual endpoints with bounded incidence gives
\[
 \|{\rm coeff}(R_{\xi,h})\|_{\ell^2}^2
     \le Cg^2\|\xi\|_\infty^2\sum_y |h_y|^2 d_y^4.
\]
The identical bound for \(L_{\xi,h}\) has \(d_y^2\) in place of \(d_y^4\).
These upper estimates do not require spatially smooth weights.

## Comparison at the original signed normalization

Use the physical positive spatial marginal, bounded coherent CAR
half-transport and two-arc weighted Young as in the spatial
plaquette-moment and complete magnetic sum bounds. At the original
mass \(m_N\to0\) on the stipulated isotropic sequence those bounds give
uniform integrability of \(\beta d_y^2\), uniformly by translation and
fixed patch size. Compactness then gives \(\beta\omega(d_y^4)=o(1)\) by
splitting at \(d_y\le\delta\) and then sending \(\delta\) to zero.
Consequently, uniformly at the original disjoint reflected cuts,
\[
 \|U_{R_{\xi,h}}(u)\|^2=o(g^2/\beta)\|\xi\|_\infty^2\sum_y |h_y|^2,
 \qquad
 \|U_{L_{\xi,h}}(u)\|^2=O(g^2/\beta)\|\xi\|_\infty^2\sum_y |h_y|^2.
\]
All ordered contacts of the **double** variation remain represented
by the whole guarded reflected-class identity. This split acts on
the exact single odd descendant inside the reflected Gram; it does
not remove terms of the unreflected double variation.

If the original guard permits the same parameter plateau and a
reserve of macroscopic empty time on both sides, the exact time
multiplier \(\sinh(\epsilon)^k\) and the earlier/later cut comparison
separately apply to both marks. Thus for each fixed \(k\) the squared
error is \(a^{2k}o(g^2/\beta)\|\xi\|_\infty^2\sum |h_y|^2\), where
\(a\asymp1/N\). Cauchy–Schwarz gives the same order for the difference
of the exact and neighboring squared norms, summed over both
derivations in the full guarded double-Ward Gram. The \(o(1)\) is
not a cutoff power or a bound after division by an unknown norm.

At the previously constructed period-four node the neighboring
mark samples curvature at a different site from its gluino, exactly
where a same-site row missed it. Correlators of \(L_{\xi,h}\) are
not thereby bounded by those of a known conserved same-site
current. No total-stress alignment, macroscopic lower, or score
claim follows.

## Nonzero microscopic contact for the actual descendant

There is a contact floor, not a finite physical-time lower. Set
\(h_y=N^{-3/2}\), and use one fixed constant spatial spin profile
on the guarded time plateau. For a canonical annihilation
polarization of the complete exact descendant, write the bare
spatial row as \(gN^{-3/2}(f_x(U))_x\); in particular \(f_x\)
collects all occurrences supplying the **same** gluino site before
its squared norm is taken. Each \(f_x\) is a gauge-covariant
fixed-patch coefficient. Select the polarization so that its
period-four transverse linear coefficient does not vanish
(the known endpoint computation gives a nonzero
\(\gamma_2\xi\) coefficient, so some canonical polarization is
nonzero). The same selection also works for the neighbor mark:
its discarded term starts at quadratic order.

The physical spatial local-tilt argument of the near-pole native
magnetic-contact packet applies to
\(h_\beta(U)=\min(1,\beta\|f_0(U)\|^2)\).
The mass-zero cap proof there only needs the bounded marker and
fixed support; the negative-mass transfer comparison is unchanged.
For the pure Gaussian comparison, gauge-fix a tree in the fixed
patch and linearize its remaining chords, which are products of
a bounded number of conjugated faces. On bounded scaled face
coordinates the scaled coefficient \(\sqrt{\beta}f_0\) is its
linear rooted curvature map plus \(O(\beta^{-1/2})\) with constants
depending on the fixed coordinate bound. For the unbounded chart
variables the argument uses the bounded Lipschitz limit test
\(\min(1,\|f^{\rm lin}_0\|^2)\) and Gaussian tightness,
not a quartic moment. These are precisely the fixed-support
test and bounded-tilt conditions from that pressure argument:
the actual test is gauge invariant, translated copies overlap
each link only \(O(1)\) times, and the leading map belongs to
the same finite spatial curl Gaussian law. Opposite-sign
fixed tilt secants therefore give
\[
 \lim_N \omega_N\bigl(\min(1,\beta\|f_0\|^2)\bigr)
   = \mathbb E_{\rm Maxwell}\min(1,\|f_0^{\rm lin}\|^2)>0 .
\]
For positivity, the period-four Abelian field is an exact
curl direction. Its nonzero coefficient exhibits a nonzero
transverse Fourier multiplier at \(p_3=\pi/2\), \(p_1=p_2=0\).
The multiplier is nonzero on an open set by continuity;
equal-time spatial curvature restricted from the four-dimensional
Gaussian has positive variance in this direction. This uses
an open set, not a single nonzero-probability plane wave.

In the actual coherent source map let \(a_f\) be the
annihilation operator conjugated by the native same-slice
density as in that contact packet. The exact CAR contact is
\(\{a_f,a_f^\dagger\}=g^2 N^{-3} f^\dagger b^{-1} f\)
as a gauge multiplication operator. The canonical upper
bound on \(b\), spatial translation, and the clipped mean
just proved give
\[
 \omega_N(\{a_f,a_f^\dagger\})\ge c\,g^2/\beta .
\]
The corresponding upper follows from the spatial plaquette first
moment. Thus the explicit neighbor replacement is accurate
relative to a real microscopic coefficient scale for this probe.
This is the coherent anticommutator of the selected channel,
not a literal coincident Grassmann product or an assertion
about its low-gap reflected norm. The bound does not identify
the current with the canonical total shear or establish
a positive double-Ward residual at macroscopic times.
