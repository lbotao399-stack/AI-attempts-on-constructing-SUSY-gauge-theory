# Fixed-spacing spatial extraction

## Algebra and subsequence

Fix positive spacing $a$, even temporal period $T$, $m\in(0,1]$
and finite couplings. Use bounded Borel link coefficients on finite
spatial patches times the time circle, with all ordered Grassmann
polynomials there, gauge-invariant on the complete word. Include the
completion in [the word norm](block.md) at $\mu=m$, with either
the raw multiplication or the transported product and involution.
The same bounds hold for integer time translates and their
absolutely summable smearings. For the spatial side $S$ use even
periods and seam moves outside any fixed patch.

The normalized gauge density has relative entropy at most $C S^3 T$
against probability Haar. After division by face peaks the numerator
is bounded by one. Integrating on a fixed identity ball per link and
using $p_m\ge m^{2dS^3T}$ gives the required lower partition bound.
Pack $c_B S^3$ disjoint translates of a patch $B$ times the time
circle. Entropy subadditivity as in [planes.md](planes.md) bounds
the marginal density $f$ by

$$
 \int_{\{f>H\}} f\,dU\le (CT/c_B+1/e)/\log H,\qquad H>1.
$$

Each degree $b$ monomial coefficient density is dominated by
$m^{-b/2} f$. Extract on a countable dense set of continuous tests,
all coordinate monomials and a patch exhaustion. For a bounded Borel
test approximate in Haar $L^1$ by continuous tests with the same
supremum bound. Split at $H$ using the displayed inequality.
Thus one subsequence works for **all** bounded coefficients and the
limiting marginals are countably additive. Take a common containing
patch for products, translations, gauge transformations and reflection.
Normalization, the two signed algebras and
$|\omega_m(P)|\le\|P\|_m$ pass to this subsequence. Norm completion
uses the uniform telescoping estimate of block.md. In particular
every uniform finite-volume reflected lower bound on the specified
words survives with precisely its error. We give a vanishing bound
on an expanding patch, independently of the later interacting fit.

## Comparison in variation

Temporarily fix this $m$ and send the common coupling parameter
$\alpha$ in $g_0^{-2}=K\alpha$ to infinity with all lengths at
least $\alpha$. Here it varies independently of $a$. For a fixed
nonwrapping rectangular patch the pure and Majorana gauge marginals
converge to one another in variation uniformly in these boxes.

Use the [Gaussian rectangles](planes.md) directly in the entire
torus, with $V=S^3T$ replacing the tile size, partitioning each
axis into intervals of $L$ to $2L$. There is no outer compression.
In the upper determinant estimate compare with the free Pfaffian by
changing all bad boxes and interbox links in tree frames, using the
truncation $C_m\ell$ and charging
$C_m(\sum_{\substack{Q\\\mathrm{bad}}}v_Q+V\ell/L+
V\alpha^{-1/2}L^{5/2})$ by rank and norm. Increase $A$ at fixed $m$
for the bad tilt. In the lower set constrain all interbox links
including wraps after transverse restoration, costing
$C_m V(\ell/L+\sqrt{\ell/\alpha})$ including the free comparison.
The pure case deletes those determinant costs. Thus in either
measure the total comparison log cost is $o(V)$, and the bad
fraction tends to zero with exponential tails at each fixed
positive threshold.

Fix the tree in the patch and read scaled logarithms of its non-tree
links. On internal good translates these are finite sums of curls in
the box Gaussian up to a common root rotation and error $C_B/L$.
Indeed expand the fixed tree loops and commute the enclosed paths
to fill them by faces. Average a bounded Lipschitz test over the
simultaneous action of $G$ by gauge invariance. This removes the
rotation, preserving scaling since $K$ agrees on permuted blocks.
The empirical test on all internal translates is $C_B/\sqrt V$
Lipschitz in the independent normals by the bounded curl covariance
and finite multiplicities. Its fixed-size deviations cost $e^{-c_B V}$
in probability. Boundary translates occupy $O_B(1/L)$, and dropping
bad translates costs their volume fraction times the supremum.
The expectation of the Gaussian average has the same limit for both
laws. The trace-norm projector comparison of planes.md applies to the
fixed fillings, losing $O_B(V/L)$ over the diagonal blocks. The
remaining periodic covariance converges by Fourier integration,
uniformly as the shortest period increases, by excluding a small ball
about the only symbol discontinuity. Square roots are uniformly
continuous on this bounded finite-dimensional positive cone.
Translation invariance with seam moves gives the common weak limit
and tightness for a fixed patch. The same estimates bound incident
scaled face chords in probability. Use a cemetery state outside the
chart of the non-tree links. Its probability tends to zero.

Tree rotations in the patch are independent Haar by a change of
variables also on incident links. In the remaining coordinates cut
off smoothly above $2R$ in all scaled logs and incident scaled face
chords, retaining the region below $R$. The lost mass is uniformly
small at large $R$. For fixed $R$ the scaled marginal densities on
the chart have bounded first derivatives in $L^1$. A derivative moves
one link by $O(\alpha^{-1/2})$. On the retained support the changed
Wilson terms cost $O(R)$, the collars are bounded below and smooth,
and the log Pfaffian derivative costs $C/(m\sqrt\alpha)$ by
[the single-link estimate](paths.md). Haar and cutoff derivatives
are bounded there, the latter integrated against the uncut density.
All other factors remain undifferentiated. Convolving at width $h$
therefore costs $C_{R,m}h$ in variation. The convolved densities
are uniformly bounded and equicontinuous on a compact set, giving
finite nets first at fixed $h,R$ and then for the uncut laws.
Their common weak limit identifies the variation limit. Undo the
common scaling and independent tree rotations. This proves the stated
comparison for arbitrary bounded readings, with no modulus of continuity.


## The positive auxiliary form

We verify the sign of the free spin comparison explicitly.
At antiperiodic spatial momentum $k$ let
$B=\sum_{\substack{j=1,2,3\\\mathrm{spatial\ axes}}}(1-\cos k_j)$,
$v_j=\sin k_j$, $x=\cos p_4$,
$w(x)^2=1+B^2+|v|^2-2Bx$. Put
$A=(1+m)/2$, $r=(1-m)/2$, $c=A^2+r^2$, $d_0=2Ar/c$,
$u=(A^2-r^2)/c$. Multiplication by the adjoint gives

$$
 D_m^{-1}=\frac A c+
 \frac r c\frac{u(x-B)-i\gamma\cdot v-i\gamma_4\sin p_4}
                   {w(x)+d_0(B-x)} .
$$

At $m=1$ only the local term remains. Otherwise $B>0$ and the
scalar reciprocal is a positive integral of $(z-x)^{-1}$. With
$z_*=(1+B^2+|v|^2)/(2B)>1$ the density for $z>z_*$ is

$$
 \frac{\sqrt{2B(z-z_*)}}{\pi(d_0^2(z-B)^2+2B(z-z_*))}.
$$

If $B<z_*$ add the atom at $w(z)=d_0(z-B)$ with weight
$(B/w(z)+d_0)^{-1}$. The principal-root denominator has strictly
negative imaginary part in the upper half-plane, decreases on
the real axis before the cut, is positive at one and ends at
$d_0(B-z_*)$. Cauchy's formula gives the stated jump and pole.
The large circle vanishes and the cut endpoint is at worst an
inverse square root.

For $l=t+t'-1$ between one and $T-1$ the reflected cross kernel
is the spatial Fourier average of the time transform of
$(-\gamma_4)D_m^{-1}$ with $C,C^\dagger$ on the two sides, and
the color identity. Indeed the field contraction is $D_m^{-1}C$
and reflection acts by $C\gamma_4$ with reversed time argument.
The local term drops. For $z=\cosh E$ the signed geometric images give

$$
 \frac1T\sum_{\substack{p_4\\\mathrm{AP\ momenta}}}
 \frac{e^{-ilp_4}}{z-\cos p_4}
 =\frac{e^{-lE}-e^{-(T-l)E}}{\sinh E(1+e^{-TE})}.
$$

The adjacent difference for $i\sin p_4$ leaves the integrand

$$
 \frac r c\,
 \frac{e^{-lE}(1+J/\sinh E)+e^{-(T-l)E}(1-J/\sinh E)}{1+e^{-TE}},
 \qquad J=-u\gamma_4(z-B)+i\gamma_4\gamma\cdot v .
$$

The Hermitian matrix obeys
$\sinh^2 E-J^2=d_0^2(z-B)^2-w(z)^2\ge0$ on the cut and atom.
Each exponential splits into the two half-time vectors. Fourier
summation with spatial phases is a Gram sum. Removing the internal
contractions by Wick ordering in each half is an invertible triangular
operation commuting with reflection. Different degrees are orthogonal
and equal degrees give cross determinants, since the block Pfaffian
sign cancels reversal. All exterior powers are positive.

In the pure gauge law put these free spinors in frames of mirrored
half trees joined by one temporal bond at the near cut. Invariance
under a common orthogonal color change makes the comparison
gauge invariant on the prescribed words. Fix the near crossing links
to identity by independent negative boundary gauge rotations. Then
each half array depends on its own links. Its boundary kernel on
tangential links is the product of $W(X_e Y_e^{-1})$, positive by
[finite.md](finite.md). At the far cut average this kernel on one
argument over endpoint gauges. Simultaneous gauge action preserves
the kernel, hence acts unitarily on its Gram space. Its average is
an orthogonal projection. The far kernel is thus positive and still
integrates the temporal holonomy. Multiplication with the spin Gram
kernel and the reflected internal weights proves positivity for
every bounded coefficient on the full physical word.

## Explicit defect on expanding patches

For $n=32\cdot3^j$, $a=1/n$, $m_n=n^{-2}$ take the patch of radius
$n^2$ about the near cut, including link endpoints. At fixed $n$ extend
its mirrored trees to the halves. Local covariances in these frames
approach the corresponding free entries in mean absolute difference
as $\alpha$ increases with all periods at least $\alpha$. Indeed
[the path expansion](spectral.md) at $m_n>0$ gives a fixed-length
approximation at any chosen error. After tree closure every path
is an adjoint loop in a fixed enlarged patch, converging to identity
by the comparison above. The spin signs agree. Entries are bounded
by $1/m_n$ so finite Pfaffian expansion transfers the estimate to
all patch monomials. The remaining change to the pure gauge marginal
costs its variation times the fixed free bound.

Let $D_B=4d$ times the number of patch sites. Choose $\alpha_n$ the
first integer threshold above which all these finitely many errors
per monomial, including the gauge change, are bounded by
$2^{-2D_B}e^{-4n^2}$ uniformly in periods at least
$\max(\alpha,8n^2+8)$. Existence follows from the two uniform
limits. Use $\alpha_n$ and the least even $T_n$ above both bounds.
Each exterior coordinate coefficient is at most the word norm.
Expand the two halves, use the positive comparison, then extract
as in the first section. For every even $S\ge T_n$ and the same
spatial subsequence,

$$
 \omega_{m_n}((\Theta P)P)\ge -e^{-4n^2}\|P\|_{m_n}^2 .
$$

This holds throughout the patch positive-time algebra, including
finite linear combinations. For a norm error $r$ add
$2r\|P\|_{m_n}+r^2$ to the error bound. For unrestricted supports
the error is at most $\|P\|_{m_n}^2$. The patch exhausts every
fixed physical compact and even $\|P\|_{m_n}\le e^{n^2}$ gives a
vanishing defect there. This auxiliary choice of couplings in B07
does not assert a bound on the calibrated trajectory in B02.

