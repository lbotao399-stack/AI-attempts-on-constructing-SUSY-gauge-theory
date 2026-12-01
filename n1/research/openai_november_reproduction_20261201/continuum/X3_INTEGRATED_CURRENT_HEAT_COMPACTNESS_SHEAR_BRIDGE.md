# Actual macroscopic current heat compactness, and its limit for shear

Input: the full spatially normalized \(E+B\) upper estimate in
lattice-mass/near_pole_spatial_sum_and_marked_mass_response.md on the
original signed AP history. This gives quantitative physical-time
compactness and two genuine fine-time-difference gains in the
odd channel. It locates the exact SO(3) shear contact where a
transfer to the even channel would be needed. No bare Maxwell
law, shear lower, physical massless wave normalization or score
change is asserted.

## 1. Weighted complete odd spatial sums and two-sided thermal heat

Fix a finite physical torus of temporal period \({\cal L}\),
\(a={\cal L}/N\). Keep the original Gauss projection, AP
denominator Z, spin seams and near-pole real \(m_N\to0\)
regime of the input. For a bounded real spatial test f use
the actual full two-layer clover, with weights
\(N^{-3/2}f(a\mathbf x)\) in its spatial sum. Its absolute
actual square bound is \(C\|f\|_\infty^2/\beta\).
This extension of the supplied zero-momentum bound follows
within its proof: each based derivative CAR coefficient
receives f, so incidence and commutator sums change by
at most \(\|f\|_\infty^2\); the local fermionic-force
anticommutator sum does likewise. The scalar force and
magnetic linear-source coefficient norms are bounded
by squared weighted spatial averages. This applies
to finite spin polarizations of \(\Gamma(F)\gamma_i\lambda\):
each orientation uses the same bounded Clifford factors,
without discarding any canonical-force contact in the
opposing electric slots.

Use the genuine ordered two-arc thermal amplitude vectors
\(U_{i,N}(u)\), where i labels test f, mark channel, spin and
optionally positive incoming-parity restriction. Align the
actual widths by exact unmarked powers. Then
\[
 U_{i,N}(u+h)=e^{-hE/2}U_{i,N}(u),\quad
 E=\log(\lambda_r/\lambda_j),\quad
 G_{ik,N}(u)=\langle U_{i,N}(u),U_{k,N}(u)\rangle .
\]
Both orientations and equal gaps are retained in the
unprojected form; E is an ordered transfer gap, not a
background Wilson singular value.

Fix a physical anchor \(s\) strictly inside \((0,{\cal L})\),
\(au_N\to s\), and a fixed \(\delta>0\) small enough that
\(u_N\pm\lfloor2\delta/a\rfloor\) are admitted and
macroscopic. Splitting the two signs of E, apply the
original spatial upper at the respective earlier/later cuts.
The unused physical margin pays integer rounding. This gives
\[
 \int e^{\delta|E|/a}\,\beta\, d\|U_{i,N}(u_N)\|^2(E)
                      \le C_{s,\delta}\|f\|_\infty^2 .       \tag{1}
\]
Thus the actual \(\beta\)-weighted physical-energy tail
\(|E|\ge La\) is \(O(e^{-\delta L})\), and all fixed moments
of \(|E|/a\) have factorial bounds. For cross rows use
Cauchy–Schwarz in the same augmented positive spectral
measure. No comparison to a positive sea determinant
or a different thermal partition is made.

## 2. Genuine compactness and normalized difference gains

Push the augmented \(\beta\)-weighted matrix measure
to \(\xi=E/a\). For any fixed finite source family, (1)
gives weak relative compactness on \(\mathbb R\) and
uniform integrability against every fixed polynomial
in \(\xi\). Polarization gives all matrix entries.
A common subsequence on countably many dense smooth
spatial tests extends by the uniform sup bound to
the same continuous spatial test family for these
two-point pairings.

The exact spectral functions \(\beta G_{ik,N}(u_N+z/a)\)
for \(|\Re z|<\delta\) use only powers of the **unmarked**
arcs to interpolate noninteger elapsed time. They are
locally uniformly bounded and holomorphic. Exponential
integrability in (1) gives convergence along the
subsequence on smaller strips and convergence of
each fixed time derivative there. Rounding to integer
cuts costs \(O(a)\) in these units on compact interior
subintervals. This is actual fixed-period physical-time
two-point compactness in **\(\sqrt\beta\)** current units.
It is neither canonical \(a^{-2}\sqrt\beta\) compactness
of the current nor an absolute-energy vacuum projection.

A centered fine-time difference **of a half-amplitude**
is implemented by shifts of the actual source at relative
elapsed times \(\pm2\):
\[
  {\cal D}U(u_N)=[U(u_N-2)-U(u_N+2)]/2
                          =\sinh(E)\,U(u_N).
\]
A fixed number of these shifts fit in the guarded
supported slab for all large N. As
\(|\sinh(a\xi)|\le a|\xi|e^{a|\xi|}\), (1) gives
\[
  \beta\|{\cal D}^{\,k}U_{i,N}(u_N)\|^2
              \le C_{k,s,\delta}\,a^{2k}\|f\|_\infty^2.     \tag{2}
\]
This also holds after the same positive transfer projection
\(\mathbf1_{|E|\le La}\), with exponentially small tail
in L upon allocating a smaller reserve in (1).
In particular **two** fine differences give bounded and
tight actual pairings in \(a^{-2}\sqrt\beta\) units,
with limiting multiplier \(\xi^2\) per mark. Three
or more fixed fine differences vanish in those units;
one difference gives only an \(O(a^{-1})\) upper for the
norm. The \(a^{-2}\) is the spatial engineering factor
relative to \(N^{-3/2}\) for a dimension-\(7/2\) source
(up to fixed physical volume constants), and \(g^{-1}\)
is proportional to \(\sqrt\beta\). These gains are for
**differentiated** propagating source slots, not literal
equal-time contact products.

The same spectral argument gives concrete absolute
macroscopic signed Ward-row estimates: undifferentiated
spin readouts \(O(\beta^{-1})\), centered first differences
\(O(a/\beta)\) including the original electric
\(\tau_i\) rows, and centered second differences
\(O(a^2/\beta)\). Finite gamma traces of the full
mixed matrix are bounded by the positive diagonals
and their exact spectral multipliers. In products of
two independently integrated reads apply this on each
original normalized history; no unproved lower
denominator enters.

## 3. Exact SO(3) off-diagonal Clifford bridge

Use the [actual bare variation and full lattice current](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/stage30_20261124/wilson/ward/current_and_ward.md):
\(Q_\xi\lambda^c=-g^{-1}\Gamma(F^c)\xi\) and
\(S_i=\sum_c\Gamma(F^c)\gamma_i\lambda^c\), where
\(\Gamma(F)=\tfrac12\sum_{\mu\nu}\gamma^{\mu\nu}F_{\mu\nu}\).
Write \(D_\xi Q_\xi S_i\) for the 4-by-4 coefficient of
the commuting profile spinor \(\xi\), locally constant
only on the guarded stencil, not around the AP torus.
For \(i\ne j\) the Euclidean Clifford identity is
\[
  \tfrac14\operatorname{Tr}[
            \gamma_j\Gamma(F^c)\gamma_i\Gamma(F^c)]
                       =2\sum_\rho F_{i\rho}^c F_{j\rho}^c .
\]
Indeed diagonal blade pairs yield only \(\gamma_i\);
a nonzero cross contribution shares the third axis
\(\rho\) and the two blade orders produce equal
\(\gamma_j\) coefficients. Therefore the actual
symmetric off-diagonal Ward variation satisfies
\[
 -\tfrac1{16g}\operatorname{Tr}[
           \gamma_jD_\xi Q_\xi S_i+\gamma_iD_\xi Q_\xi S_j]
    =g^{-2}\sum_{\rho,c} F_{i\rho}^c F_{j\rho}^c
                          +{\cal L}^{\rm Ward}_{ij}.         \tag{3}
\]
The remainder is the literal projected
\(Q_\xi\Gamma(F)\gamma_i\lambda\) and its companion,
using all oriented Wilson directed plaquette-link
derivatives. It has degree two in gluinos, including
both electric placements and actual coherent contacts
when their source stencils coincide. A nonconstant
profile brings its additional exact endpoint terms.
The gauge part in (3) is exactly the native gauge
channel of x3_native_t12_two_separation_gate.md.
No identification of \({\cal L}^{\rm Ward}_{ij}\)
with its affine fermion channel or with a dispensable
improvement is assumed; that is an actual same-history
stress matching question.

The odd heat compactness in (1) is not preserved by
taking \(Q_\xi S_i\) without a new estimate. A finite
lattice variation of the source is not a bounded
Liouvillian multiplier or a reconstructible charge
operator on the compact vectors from §2. In particular
(3) does not produce a tight even shear norm or remove
fermion cross terms. The sharp even two-time Schur
criterion still needs its actual signed gauge–fermion
mixed response and physical source normalization.
The present result can pay residual terms once an
exact finite Ward identity places **two or more
genuine fine temporal differences** on a propagating
integrated current slot. Equal-time contacts and
generic plaquette variations get no such gain.
In the screened one-loop-matched history the resulting
compact odd measure may be zero. No nonzero even
shear Schur margin follows from the absolute estimate.

## 4. Quantitative clock-interpolation error at the original source scale

One consequence beyond qualitative compactness is a safe
rate for correcting the **temporal stencil error**, which
otherwise can be order one in the canonical units. Let
\(\xi=E/a\) and use the same actual anchor, supported
half-amplitudes and measure as §2. In the exact spectral
interpolation the physical derivative multiplier is
\(\xi\) (with the convention of \({\cal D}\)), while the
original central symbol is \(\sinh(a\xi)/a\).
Taylor's remainder and (1) give
\[
 \left\|\sqrt\beta\Big[
 a^{-2}\big(\sinh(a\xi)/a-\xi\big)-\xi^3/6\Big]U_{i,N}
 \right\|\le C a^2 .
\]
The cubic corrective term thus has an actual bounded
subsequential compact pairing in \(\sqrt\beta\) units,
and need not be negligible in the canonical normalization
of the derivative. A fourth-order comparison symbol built
solely from actual supported fine shifts is
\[
    D^{(4)}_a(\xi)
       =\frac{4\sinh(a\xi)/3-\sinh(2a\xi)/6}{a}.
\]
Its cubic Taylor error cancels, with remainder bounded
by \(C a^4|\xi|^5e^{2a|\xi|}\).
Consequently
\[
   a^{-2}\sqrt\beta\,
      \|(D^{(4)}_a(\xi)-\xi)U_{i,N}\|\le C a^2 .
\]
One may use this as an **interpolation comparison** in
a proposed Ward/shear check, either retaining the exact
difference between the original and comparison symbols
or explicitly paying the cubic term above. It is not
license to replace the bare Ward divergence in the
action or to subtract its local contacts. The bound
does not compare composite shear channels: it isolates
the derivative-shift approximation error on genuine
propagating current slots, leaving the renormalized
even Schur input exactly as before.
