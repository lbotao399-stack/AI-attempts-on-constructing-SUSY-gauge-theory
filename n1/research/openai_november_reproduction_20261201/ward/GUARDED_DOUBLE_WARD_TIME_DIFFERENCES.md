# Exact time-difference bounds for the guarded double Ward Gram and the native current defect

Use original Wilson–Majorana AP transfer, Gauss physical projection, signed
normalization \(Z\), and support conventions from
lattice-ward/odd_double_ward_reflected_square_reduction.md. The two
different defects below must not be identified. \(B_d\) is the full odd
Ward-density insertion for an odd derivation d; \(\mathcal R=m\chi+\Phi\)
is the complete native propagating odd supercurrent mark of
lattice-ward/native_supercharge_defect_scale_gain.md.

## Reflection and an actual comparison for the full double Ward Gram

Let \(F\) be a strict positive-time even probe of bounded lattice time
width. Choose d,e stationary on the union of a fixed family of
translated stencils of \(F\), including the finite interaction halo,
and guarded away from both reflected cuts and from the AP seam.
For example use common time-plateau profiles with a fixed spatial
profile; all their edges and resulting density insertions remain
in the positive half. The reflected derivations have the disjoint
halo required in the original guarded proof. On each translated
probe, d and e then intertwine native translations exactly; plateau
ends occur outside the stencil and are still included in B_d/B_e.

Write \(\Delta F=(F_{-1}-F_{+1})/2\) for one centered translation
difference, and take \(\Delta^k F\) in the guarded union.
The complete double Ward expression, including its derivative on
the defect and ordered product terms, satisfies
\[
 \begin{aligned}
 W_k(u)
 &:=\Re(\Delta^k F,\{d,e\}\Delta^k F)_{\rm AP}
      +\Re\omega_{\rm AP}\bigl(R_{\rm odd}
                (\Theta\Delta^k F)\Delta^k F\bigr)\\
 &=\sum_{v=d,e}\|B_v\Delta^k F\|_{\rm AP}^2
  =\sum_{v=d,e}\|\Delta^k(vF)\|_{\rm AP}^2
  =\int |\sinh \epsilon|^{2k}\,d\nu_u(\epsilon).
 \end{aligned}
 \tag{1}
\]
Here \(u\) is the source-to-reflected-source gap at the anchor, the
signed transfer weights have been assembled into the positive
descendant spectral measure \(\nu_u\) (sum over d,e), and
\(\epsilon=\log(\lambda_i/\lambda_j)\) is the signed ordered transfer
gap. Padding unmarked powers aligns the fixed widths. Moving a
positive source by one lattice time step moves its reflected diagonal
gap by two; in the reflected half-amplitude the two shifts therefore
act by \(e^{\pm\epsilon}\). The whole mark moves, including every cut
leaf and contact. One may instead use a projected Gram provided the
common projection commutes with the two unmarked powers; (1) for the
literal unprojected double Ward expression needs no such projection.
In the proof the replacement of \(B_v\Delta^k F\) by \(v\Delta^k F\)
is a whole reflected-class identity. It is **not** a termwise
differentiation or translation of \(B_v\) itself.

Let \(u\pm H\) be admitted translated reflected gaps with the same
complete descendants (and with the necessary plateau/guards); choose
integer parity as needed. Then, for \(H>2k\),
\[
 W_k(u)\le
 \left(\frac{2k}{e_{\rm nat}(H-2k)}\right)^{2k}
 [W_0(u-H)+W_0(u+H)]\qquad (k\ge1).
 \tag{2}
\]
This follows from \(|\sinh x|\le |x|e^{|x|}\), optimizing
\(x^{2k}e^{-(H-2k)x}\), and comparing each spectral half to
the appropriate earlier or later actual cut. There is no modified
period, vacuum normalization, or positive replacement of the sea.
Formula (2) is relative to **the same full, undifferentiated
descendant Gram** at its two neighboring cuts, not a relative bound
to \(\|\chi\|\) or to a proposed even translation.

For the actual full-clover spatial magnetic even probe of
lattice-ward/connected_magnetic_stress_descendant.md (not the total
stress), at \(H\asymp a^{-1}\) its complete bare descendant bound
gives
\[
 W_k(u)\le C_k a^{2k}\frac{g^2}{\beta}
   (\|\xi_d\|_\infty^2+\|\xi_e\|_\infty^2)\sum_x |h_x|^2 .
\]
With magnetic \(h_x=a^{-1}h_{\rm phys}(ax)\) and
\(\xi_{\rm cell}=a^{-1/2}\xi_{\rm phys}\) this is
\(O(a^{2k-6}g^2/\beta)\). Thus the established engineering upper
for k=2 is \(O(a^{-2}g^2/\beta)\), not O(1).
At k=3 undivided differences vanish, but these are a different
even test, not the stress in the original proposed anticommutator.
Dividing by \(a^{2k}\) to keep the finite derivative units removes
the gain. No lower bound on \(W_0\) or control of the signed residual
relative to the proposed even energy follows.

## The complete propagating current defect has a real relative bound

By the exact disjoint native Ward equation of
lattice-ward/native_supercharge_defect_scale_gain.md,
\[
 U_{\mathcal R}=(\cosh\epsilon-1)U_\chi-\sinh(\epsilon)U_{S_0},
\]
with the time sign oriented so the D multiplier is \(\sinh\epsilon\).
This equation only concerns disjoint marked amplitudes. Coincident
EOM contacts are not replaced. The two terms of \(S_0=\gamma_0
(\chi^B-\chi^E)\) obey the complete original full spatial estimate
and two-sided heat bound, using real spin rotations and their
bounded polarizations, with both electric contact marks retained.

On \(P_L=1_{\{|\epsilon|\le La\}}\) at the same anchor,
\[
 \left|\|P_L a^{-1}U_{\mathcal R}\|-
             \|P_L(\epsilon/a)U_{S_0}\|\right|
 \le \frac{aL^2 e^{aL}}2\|P_L U_\chi\|
     + \frac{a^2L^3 e^{aL}}6\|P_L U_{S_0}\|.
 \tag{3}
\]
Indeed apply the triangle inequalities to
\(P_L(a^{-1}U_{\mathcal R}+(\epsilon/a)U_{S_0})\) and bound the
exact hyperbolic Taylor remainders pointwise. In particular the
leading size is the true energy moment of the **same** projected
current, including zero gaps and both arc orientations. There is no
assumed lower denominator. If a projected trial has nonzero norm,
one may divide by that actual norm; equivalence with a sharp leakage
bound still requires arithmetic control of the actual \(\chi/S_0\)
ratio and that energy moment.

Globally the two-sided heat law implies
\(\|\sqrt\beta\,U_{\mathcal R}\|\le C a\) at physical interior
anchors. More precisely in \(\sqrt\beta\) units the vector
\(a^{-1}U_{\mathcal R}+(\epsilon/a)U_{S_0}\) has norm O(a).
This follows by reserve allocation to the integrable scaled-gap
fourth and sixth moments in the two-sided heat estimate; multiplying
a polynomial by \(e^{2a|\epsilon/a|}\) uses only a portion of the
fixed physical exponential reserve. Consequently every joint
two-point compactness subsequence for \(\sqrt\beta U_\chi\) and
\(\sqrt\beta U_{S_0}\) identifies the rescaled full propagating
\(\mathcal R\)-pairings with those of \(-(\epsilon/a)U_{S_0}\)
on the limiting scaled-gap measure. This is a derivative statement,
not a demonstration that the energy moment vanishes or that a
nonzero physical charge survives.

Equation (1) handles the full double Ward contacts at the guarded
level. Equation (3) handles the full propagated \(\mathcal R\) only
in the native propagating-current comparison. Neither identifies
the actual stress descendants with \(S_0\), proves ordinary or
staggered fit, establishes a positive even-energy margin, or changes
the score.

## Local algebra does not transfer the complete-current estimate to the magnetic descendant

There is a concrete pointwise obstruction to a same-site coefficient
domination. It concerns local polynomials, not the physical transfer
norm or a renormalized operator-mixing theorem.

Take a large spatial period divisible by four. Use a static commuting
one-color field, with only links in the 1 direction nontrivial:
\(U_1(x)=\exp(t A_1(x_3) Z)\), where \(Z\in\mathfrak{su}(2)\)
is fixed and \(A_1=(0,1,0,-1)\) cyclically. Any native full clover
curvature at \(x_3=1\) is exactly zero. For \(F_{13}\) this is
the cancellation between the two equal-weight, oppositely displaced
commuting plaquette logs/quaternion-vector parts with angles
\(t(1-0)\) and \(t(0-1)\); all other planes are flat.
Therefore the coefficient of a lone \(\lambda_x\), \(x_3=1\),
in any native same-site \(\Gamma(F)\gamma_i\lambda\) or
\(\Gamma(F)\lambda\) current is zero. This stays true with arbitrary
finite scalar/Clifford polarization and spatial weights on these
same-site marks. It also stays true for sums of their static
bounded time translations evaluated at the fixed Grassmann
coordinate, since shifting a whole same-site mark cannot move
the curvature off its corresponding gluino.

For the even magnetic shear in (1) with constant spatial weight,
differentiating its quadratic jet in the transverse axis-2 link
gives \(-\delta_3^2 A_1=A_1\), up to the nonzero common clover
normalization, where \(\delta_3 f=(f(\cdot+1)-f(\cdot-1))/2\).
At \(x_3=1\) the native d endpoint contributions add, because the
background and probe are homogeneous in \(x_2\). The one-color
descendant coefficient has a nonzero term proportional to
\(g t\gamma_2\xi_x\). For a nonzero generic profile and all
sufficiently small nonzero t its exact coefficient is nonzero by
analyticity. The gauge Ward divergence uses the endpoint difference
instead and vanishes on this background.

Thus no uniform pointwise domination of this descendant coefficient
by a sum of the known same-site current coefficient squares at
that gluino coordinate exists, even in the flat-field neighborhood.
Neither physical reflected mixing nor control by actual neighboring
covariant-derivative marks is ruled out. This explains why (2) has
the same native descendant Gram on its right; carrying the known
two-point compactness of \(\chi\) into that Gram requires another
ingredient.
