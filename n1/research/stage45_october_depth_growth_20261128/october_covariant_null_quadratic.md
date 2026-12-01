# Exponentially local removal of matched gauge quadratics in intrinsic curvature

This note proves a local identity that is useful for matching a
nonlinear compact gauge action to a reference with the same exact
flat Hessian. An exponentially local convolution of two plaquette
curvatures can have zero quadratic form on all linearized link
curls without being the zero convolution. In four dimensions the
difference is a sum of contracted Bianchi factors and one
orientation-odd coefficient. The removal can be performed in an
exponentially weighted Laurent coefficient norm. Its compact
covariant version is of cubic size on an intrinsic plaquette
domain, with explicit supported atoms. This is a statement about
the quadratic-curvature component to be matched. It does not
identify the globally integrated scalar output.

## Bounded exact homotopy of the lattice curl complex

Use the scalar Laurent coefficient algebra \(\mathcal A_s\)
with norm \(\sum_n e^{s|n|_1}|f_n|\), where \(s>0\)
and \(z^n=z_1^{n_1}\cdots z_4^{n_4}\). Let \(a_i=z_i-1\).
On \(\Lambda^p\mathbb C^4\otimes\mathcal A_s\) use
the contraction \(\partial=\sum_i a_i\iota_i\).
For each coordinate, put
\[
 D_i f=\frac{f-f|_{z_i=1}}{z_i-1},\qquad
 h_i=e_i\wedge D_i.
\]
These are Laurent series operators, including at \(z_i=1\).
For a single positive power \(z_i^n\), its difference
quotient is \(1+z_i+\cdots+z_i^{n-1}\). For \(n<0\)
the quotient is \(-z_i^{-1}-\cdots-z_i^n\).
In both cases the weighted norm is bounded by
\((1-e^{-s})^{-1}e^{s|n|}\).
Let \(P_i\) delete exterior monomials containing \(e_i\)
and evaluate their other coefficients at \(z_i=1\).
It commutes with \(\partial\). On the two sectors with
or without \(e_i\) the quotient rules give
\[
 \partial h_i+h_i\partial=1-P_i .
\]
Therefore
\[
 H=\sum_{i=1}^4P_1\cdots P_{i-1}h_i,\qquad
 \partial H+H\partial=1-P_1P_2P_3P_4 .                      \tag{1}
\]
The homotopy is bounded by \(4/(1-e^{-s})\) in sum exterior
coordinate norm. The final projection is zero at positive
exterior degree and evaluates at \(z=1\) in degree zero.
Use the same operators separately in either factor of an
exterior tensor, without an extra graded multiplication sign
between the factors.

The plaquette convention is the left-endpoint forward
difference. In the bilinear Laurent form the symbol of the
left adjoint derivative uses \(a_i(z^{-1})=-z_i^{-1}a_i(z)\).
Multiplying its index basis by the diagonal Laurent units
\(-z_i^{-1}\) converts this contraction to \(\partial_L\).
This changes the norm by at most exponentially weighted finite
translations. Convert the left factor back after the argument.
The other contraction is \(\partial_R\). In color space
the invariant quadratic is a scalar multiple of the adjoint
inner product, so it suffices to keep its spatial-form indices.

## The quadratic identity and its orientation class

Suppose \(K\) is of exterior bidegree \((2,2)\) and
\(\partial_L\partial_RK=0\). This is the full matrix
identity for zero quadratic form on link curls, after the
left convention change. For a real action take its symmetric
convolution representative, so vanishing of the quadratic form
for all links gives that full matrix identity by polarization
and Fourier transformation. Define
\[
 A=H_L\partial_RK,\qquad B=H_L\partial_R A .
\]
Then \(\partial_L A=\partial_R K\) and
\(\partial_L B=\partial_R A\), because the two contractions
commute and the relevant degrees are positive. Here \(B\)
has bidegree \((4,0)\). Its value \(B(1)\) is
intrinsic. A different \(A\) changes it by the right
contraction of a bidegree \((4,1)\) tensor, which vanishes
at \(1\). Indeed the difference of the two \(A\)'s is
left-closed and hence left-exact, and the left contraction is
injective in degree four. Injectivity follows from (1), since
there is no degree-five exterior factor.

For a top form \(\Omega\), write \(\Delta_{p,4-p}\Omega\)
for its signed shuffle into the two tensor factors. The
terms obtained by deleting the same exterior index satisfy
\[
 \partial_L\Delta_{p+1,3-p}\Omega
        =(-1)^p\partial_R\Delta_{p,4-p}\Omega .
\]
For \(K=\Delta_{2,2}\Omega\) one can thus take
\(A=\Delta_{3,1}\Omega\) and \(B=-\Omega\).
After subtracting \(\Delta_{2,2}(-B(1))\) from the
original \(K\) and making the corresponding changes in
\(A,B\), the new \(B\) has zero value at \(1\).
By (1), \(C=H_R B\) satisfies \(\partial_R C=B\).
Then \(A-\partial_L C\) is right-closed, so
\(D=H_R(A-\partial_L C)\) gives
\(\partial_R D=A-\partial_L C\). The modified
\(K-\partial_L D\) is right-closed. A final
right homotopy gives \(E\) and the decomposition
\[
     K=\Delta_{2,2}\Omega+\partial_L D+\partial_R E .
                                                                  \tag{2}
\]
All operations in (2) have bounded Laurent coefficient norm at
the same exponent \(s\), with constants depending on
\(s\) and the fixed number of exterior coordinates.

The maps used to choose (A,B,D,E) need not respect spatial
symmetry. The class \(\Omega=-B(1)\) is intrinsic, so
its transformation under a reflection follows by applying that
reflection to an arbitrary solution for \(A,B\).
In particular a reflection in one axis acts on the Laurent
variables by inversion of that coordinate and on its differential
by the corresponding diagonal Laurent unit. On the common
evaluation \(z=1\) this exterior map is the ordinary
reflection, with determinant \(-1\). The two factors agree
there, independently of their left/right conventions. Hence the
top-form class changes sign under a one-axis reflection. For a
reflection-even scalar gauge difference it vanishes. The original
orientation-odd operator, if present, must be retained as its own
term.

## Compact covariant Bianchi difference

Let \(F_{ij}(x)=\log U_{ij}(x)\) be the small logarithm of
the elementary forward plaquette based at \(x\). Write
\(\varepsilon=\delta+\rho\) for the real intrinsic plaquette
chord bound plus a simultaneous complex link mark radius.
A face logarithm has complete coefficient norm \(C\varepsilon\)
by the four-link expansion. A real path transport of length
\(\ell\), including its marked series, has norm
\(e^{C\rho\ell}\) in the same coefficient norm.

Let \(T_i\) be adjoint transport of a forward step back to
its initial point. Define
\[
 (d_2^UF)_{ijk}(x)=(T_i F_{jk}(x+\hat i)-F_{jk}(x))
 -(T_j F_{ik}(x+\hat j)-F_{ik}(x))
 +(T_k F_{ij}(x+\hat k)-F_{ij}(x)).
 \tag{3}
\]
Its complete coefficient norm is \(C\varepsilon^2\) with the
actual cube support. A fixed cube tree gauge reduces all
its links to identity or a holonomy of a bounded-length
loop, with coefficients within \(C\varepsilon\) of identity
by the elementary plaquette filling. In these transported
frames put \(U_e=e^{A_e}\). The cube face logarithms are
\(d_1 A+O(\varepsilon^2)\). In (3) every transport differs
from identity by \(O(\varepsilon)\), so its degree-one
part is \(d_2d_1 A=0\). This proves the bound also in the
original analytic norms by multiplying the original short
unitary path transports and their marked increments.

## Exact compact quadratic reduction

For a plaquette convolution use the literal expression
\[
 Q_K(U)=\sum_{x,n,I,J} K_{IJ;n}
     \langle F_I(x),T_{x,x+n}F_J(x+n)\rangle,                 \tag{4}
\]
where the transport uses a fixed shortest coordinate path.
Keep both complete face supports and the actual path.
Two routes of length \(C(1+|n|_1)\) with the same lifted
endpoints have real transport difference at most
\(C(1+|n|_1)^2\delta\). Commuting consecutive steps into
a fixed order uses at most this many elementary plaquettes.
All intermediate paths have the same length bound, and
the real comparison telescopes through unit transports.
The complex marked increment of the difference is at most
\(C\rho(1+|n|_1)e^{C\rho(1+|n|_1)}\) by opening a marked
factor in either path. This gives supported cost
\[
 C\varepsilon(1+|n|_1)^2e^{C\rho(1+|n|_1)} .                \tag{5}
\]
Declare the two actual compared paths as its support. The
filling is used in the estimate on the intrinsic domain.

For a coefficient \(E_{I,J_3;n}\) of the right term of
(2), the expression in (4) sums right endpoints \(x+n\)
and \(x+n+\hat j\), for \(j\in J_3\), with exterior signs.
Replace the shifted endpoint path by the path through
\(x+n\) followed by one step. The change is the exact
path-difference atom multiplied by the original two
curvatures. The new sum is exactly
\[
 \langle F_I(x),T_{x,x+n}(d_2^UF)_{J_3}(x+n)\rangle .
\]
For the left term of (2), undo its finite left unit
translations. Its raw symbol \(z_j^{-1}-1\) is the forward
difference on the left face after reindexing the left
endpoint. Use the path from the left cube through its
shifted face. Move its first link through the invariant
color pairing. This gives (3) on the left leg with the
same path-difference errors. Each error is cubic by (5).

Every contributing term has connected support with
\(O(1+|n|_1)\) sites and links. This also bounds the number
of translates placing any one term at a fixed root. A
small support exponent \(b>0\) and \(\rho>0\) compared
with \(s\) let the Laurent norm absorb that root count,
the path weights and the polynomial factor in (5).
When the top class vanishes the exact expression (4) has
a supported representation satisfying
\[
       \|Q_K\|_{{\rm rooted},b,\rho}
          \le C_s\|K\|_{\mathcal A_s}(\delta+\rho)^3 .         \tag{6}
\]
The argument takes place on the cover with fixed lifted
endpoints. It applies to the corresponding periodized
amplitude, with all image paths retained and arbitrary
background holonomy. Additional finite-volume terms not
represented by that periodization need a separate estimate.

At a real base one can also compare with the compact
curvature energy, rather than the number of sites.
In a cube tree gauge, each link is controlled by the sum
of the face chords in that cube. The quadratic remainder
in (3) is therefore at most \(C\delta\) times that sum.
Schur summation over the finitely many cube positions
gives \(\|d_2^UF\|_2\le C\delta\|F\|_2\). The two
path-difference terms are also bounded in the real sum by
\(C_s\delta\|K\|_{\mathcal A_s}\|F\|_2^2\) using (5) and
Cauchy--Schwarz over each pair of translated curvature
fields. Thus the same scalar identity supplies the real
relative energy estimate
\[
       |Q_K(U)|\le C_s\delta\|K\|_{\mathcal A_s}\|F\|_2^2.     \tag{7}
\]
It is an intrinsic small-curvature bound. The full compact
large-curvature extension of the physical scalar output
requires a different estimate.

## Matching supported analytic scalar actions

Here is a sufficient position-space hypothesis under which (6)
controls an entire classical compensation. Let \(S(V)\) be a
translation and reflection invariant scalar difference. Suppose
it is a sum of actual gauge invariant analytic atoms \(f_Y(V)\).
The labels are connected cover footprints with at most \(Cn\)
links and sites when their size is \(n\); each link dependence
lies in the labeled graph. Assume a simultaneous analytic bound
at some fixed positive Pauli radius in the sum of weighted
rooted coefficient norms \(e^{s_0 n}\), uniformly at identity
and at all real bases in a fixed intrinsic small-curvature
domain. These must be actual local functions of the links in
their labels, rather than expansions at independent frozen
base points. A globally gauge invariant action with supported
atoms that are individually complex analytic on this common
gauge-stable domain can first have each atom averaged over the
real site rotations of its footprint. Its full sum is unchanged
and the bound is retained at a fixed smaller mark radius by
the three-dimensional adjoint rotation coefficient bound.
The gauge average has exactly the same actual link arguments.

For clarity, subtract the exact value at identity from each
atom and retain their total as the vacuum coefficient.
Fix a spanning tree of its footprint. Use the exact gauge
invariant expression of \(f_Y\) in the remaining chord
holonomies \(W_j\) based at the tree root. The tree gauge uses
literal path transports in the footprint, and each cycle
word has length \(O(n)\). This also works for complex marked
arguments: real gauge invariance gives invariance under the
complexified group on the connected common local analytic
domain by holomorphic continuation of the gauge identities.
One can first gauge fix the real base, then the holomorphic
increments along the same tree. The conjugations have their
complete supports inside \(Y\).

In the chord coordinates \(X_j=\log W_j\), simultaneous
adjoint invariance makes the Taylor coefficient linear in
the \(X_j\) vanish. The complete quadratic is a sum of
\(\langle X_j,X_k\rangle\) with its actual fixed scalar
Taylor coefficients, since the invariant color bilinear
forms for the adjoint of \(SU(2)\) are scalar multiples of
the dot product. The total quadratic coefficient sum is
bounded by the atom's fixed-radius coefficient norm times a
fixed radius constant: restrict all tree coordinates to zero
in the actual series at identity and read its degree two.
Neither the number of chords nor the volume enters this
radius constant.

Sort each chord loop to the trivial path by adjacent exchanges
and cancellations. Let \(W^{(j)}\) and \(W^{(j+1)}\) be the
complete loop transports before and after an exchange. There
is an identity
\[
 W^{(j)}-W^{(j+1)}
   =A_j W^{(j+1)},\qquad
 A_j=T_j(U_{p_j}^{\pm1}-I)T_j^{-1},
\]
with \(T_j\) the actual path to the exchanged corner. The
number of exchanges is \(O(n^2)\) and each word has length
\(O(n)\). In the linear curvature approximation for a chord
logarithm use \(T_j(\pm F_{p_j})T_j^{-1}\) in place of each
\(A_jW^{(j+1)}\). The exact error at that exchange is the
sum of the second-order face difference \(U_{p_j}^{\pm1}
-I\mp F_{p_j}\) transported by \(T_j\), and
\(A_j(W^{(j+1)}-I)\). The latter has size at most
\(C n^2\varepsilon^2 e^{C\rho n}\), since \(W^{(j+1)}\)
is itself a loop of length \(O(n)\). Each error uses the
two actual short words and their face. No covering area
is included in its support weight.

For \(n\le L=C_0(1+|\log\varepsilon|)\), the chord mark
radius is at most \(C n^2\varepsilon e^{C\rho n}\), hence
small compared with the fixed radius as \(\varepsilon\)
decreases. The error from replacing \(W-I\) by \(\log W\)
is quadratic in \(W-I\) and stays on the original chord.
The remainder after degree two in \(f_Y\) is bounded by
its fixed-radius budget times a fixed power of \(n\)
times \(\varepsilon^3\) with the original support.
Making both replacements in its quadratic yields additional
errors of the same form, each with support at most \(Cn\).
The two face paths via the chord root can finally be
replaced by a canonical path between their endpoints.
The change is again an exact \(O(\varepsilon^3)\) atom
times polynomial factors, by (5). All these factors,
as well as the roots introduced by added paths, fit in
a fixed fraction of the original exponential weight.

For \(n>L\) keep each exact original atom. Subtract the
same quadratic constructed from its Taylor coefficient
at identity and its formal linear face expansion. That
quadratic uses only \(O(n^2)\) short-word plaquette
incidences per chord and the actual \(O(n)\) paths. It is
globally defined on the intrinsic face domain, even where
the long chord logarithm need not be small. The original
atom, its vacuum, and this quadratic together have
tail norm at most \(C e^{-cL}\). Choose \(C_0\) large
enough that this is \(O(\varepsilon^3)\). This is an exact
decomposition for each chosen positive \(\varepsilon\).
It supplies one common positive support exponent for all
sufficiently small \(\varepsilon\).

The quadratic retained from all these atoms is (4) with a
Laurent kernel \(K\). Its coefficient norm is finite at
some \(s>0\), because every pair displacement is \(O(n)\)
and all counting factors at size \(n\) are polynomial.
The cubic remainders have bounded coefficient sum as
above. The Hessian at flat identity of this quadratic is
exactly the Hessian of \(S\): the chord-to-face
substitution has the full linearized Stokes derivative.
For the long original atoms the same fact follows from
their stipulated Taylor coefficient at identity and
absolute convergence. Thus if the complete Hessian of
\(S\) is zero then \(K\) satisfies the hypothesis of (2).

Average the exact representation over a one-axis
reflection of the action. On the linearized plaquette
fields this is the signed face reflection with finite
base shifts. In the compact reflected expression those
shifts insert bounded transports of the shifted faces.
Converting the resulting paths to the canonical choice
in (4) makes only additional cubic terms by (5).
Consequently \(K\) can be taken reflection equivariant
and its class in (2) is zero. Combining (6) with the
atomwise errors proves
\[
       \|S-S(\mathbf1)\|_{{\rm rooted},b,\rho}
                          \le C(\delta+\rho)^3 .             \tag{8}
\]
In particular a matched classical action divided by \(g^2\)
has size \(O(g^{3\gamma-2})\) on intrinsic boxes with
\(\delta+\rho\le A g^\gamma\) for \(2/3<\gamma\le1\),
provided the uniform supported analytic atom hypotheses
above hold for that actual action. The estimate concerns
the scalar classical subtraction before integration.
It does not bound its compact extension or a physical
signed normalized source.
