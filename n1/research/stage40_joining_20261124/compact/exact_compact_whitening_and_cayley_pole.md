# Exact compact two-link whitening and a complex Cayley obstruction

**24 November 2026. Human operator:** Li Botao. **AI author:** ChatGPT,
GPT-6 Astra Pro, coordinating agent. Issue #27, Wilson–Majorana C12/C13.
Input: `3a1ef24ce9aa14136449c3935b159c9be1332f9c`.

This note gives exact compact changes of variables, their full Haar
Jacobian, and a complete two-link quadratic control. The other gauge
links and all Majorana/source variables remain. The construction is a
local building block, not an all-volume whitening circuit or a completed
compact cluster expansion. In particular, a genuine scalar cross-cell
quadratic cannot be declared weak; see the companion
[compact reference obstruction](../background/cross_cell_compensator_obstruction.md).

## 1. A global radial map of the complete compact group

For a positive real scale `s`, use the following map of the full SU(2)
matrix `U`:

\[
 U\longmapsto
 \frac{2sU+\left[1-s^2+(s-1)^2\operatorname{Tr}(U)/2\right]\mathbf1}
 {1+s^2+(1-s^2)\operatorname{Tr}(U)/2}.
 \tag{1}
\]

The trace is the ordinary fundamental trace, and Haar measure is
normalized to total mass one. Every real compact matrix has
`-1 <= Tr(U)/2 <= 1`; hence the denominator in (1) is at least
`2 min(1,s^2)>0`. Both center matrices are fixed, including minus identity.
No compact configuration is removed.

To calculate the map and its measure, use the full stereographic vector
`u` only in this derivation. Its three real components are the complete
Lie-algebra tangent, with the original Pauli normalization:

\[
 U=\frac{(1-|u|^2)\mathbf1+2i\,u\cdot\sigma}{1+|u|^2},
 \qquad
 dU=\frac4{\pi^2}\frac{d^3u}{(1+|u|^2)^3}.
 \tag{2}
\]

The point minus identity is the end at infinity of (2), has no Haar atom,
and is already included by the globally smooth formula (1). The exact
normalization is

\[
 \frac{16}{\pi}\int_0^\infty\frac{r^2\,dr}{(1+r^2)^3}
 =\frac{16}{\pi}\frac{\pi}{16}=1.
 \tag{3}
\]

Equation (1) is exactly `u -> s u` in (2), and its inverse is (1) with
`s` replaced by `1/s`. It is therefore a global orientation-preserving
compact diffeomorphism. Its full Haar Jacobian is

\[
 \boxed{
 s^3\left[
 \frac{2}{1+s^2+(1-s^2)\operatorname{Tr}(U)/2}
 \right]^3.}
 \tag{4}
\]

Indeed the density ratio in (2) is exactly
`s^3(1+|u|^2)^3/(1+s^2|u|^2)^3`. Thus the Jacobian at identity is `s^3`,
and at minus identity is `s^(-3)`. The entire rational function (4),
not only its constant value, stays in every transformed physical density.

At identity, (1) sends the full tangent `iu·sigma/2` to
`s iu·sigma/2`. Equivalently it is the time-`log s` flow of

\[
 \frac{dU}{dt}=U\frac{U-U^{-1}}2.
 \tag{5}
\]

The matrix `(U-U^{-1})/2` is traceless and anti-Hermitian on SU(2).
For eigenangle `theta`, (5) gives exactly
`d theta/dt=sin(theta)` and
`tan(theta(t)/2)=exp(t)tan(theta(0)/2)`.

## 2. A compact shear with exactly unit Haar Jacobian

For any real parameter `t`, apply the following map to two complete links:

\[
 (U,V)\longmapsto
 \left(U\exp\left[t\frac{V-V^{-1}}2\right],V\right).
 \tag{6}
\]

Its inverse changes `t` to `-t`, because the second link is unchanged.
For each fixed `V`, the first map is a right Haar translation.
Compact Fubini therefore proves its unit product-Haar Jacobian exactly.
No normalization or determinant is suppressed by this argument.

At the identity pair, the complete two-link tangent map is

\[
 \begin{pmatrix}\mathbf1&t\mathbf1\\0&\mathbf1\end{pmatrix},
 \tag{7}
\]

where each identity acts on all three Lie-algebra directions. Interchanging
the links gives the lower shear. A local adjoint transport can be inserted
in the second link's tangent when different local gauge frames are used.
That transport must be independent of the link being updated: it may use
fixed coarse/background data or unchanged spectator links. Under this
condition the conditional Haar argument and complete color content are
unchanged; an arbitrary updated-link-dependent transport is not allowed.

The exponential in (6) is retained as an entire matrix function. For
complex parameters it is a holomorphic automorphism of the two SL(2,C)
factors, with the same explicit inverse and holomorphic Haar Jacobian one.
There is no stereographic denominator in this mixing operation.

## 3. A full compact realization of an exact tangent rotation

Perform, in order: the upper shear with `t=sqrt(2)-1`, the lower shear
with `t=-1/sqrt(2)`, and the upper shear with `t=sqrt(2)-1` again.
All three transformations are the exact compact maps (6).
Their full tangent product is

\[
 \begin{pmatrix}1&\sqrt2-1\\0&1\end{pmatrix}
 \begin{pmatrix}1&0\\-1/\sqrt2&1\end{pmatrix}
 \begin{pmatrix}1&\sqrt2-1\\0&1\end{pmatrix}
 =\frac1{\sqrt2}
 \begin{pmatrix}1&1\\-1&1\end{pmatrix},
 \tag{8}
\]

tensored with the identity on the complete Lie algebra. The nonlinear
compact composition also has exact Haar Jacobian one. Its group values
are not replaced by the linear right-hand side of (8).

Consider a positive full two-link quadratic form with diagonal block
`a` times the identity and off-diagonal block `b` times the identity,
where `a>|b|`. First apply (1) independently with scales
`1/sqrt(a-b)` and `1/sqrt(a+b)`. Then apply the three exact shears above.
The tangent matrix is

\[
 \frac1{\sqrt2}
 \begin{pmatrix}
 (a-b)^{-1/2}&(a+b)^{-1/2}\\
 -(a-b)^{-1/2}&(a+b)^{-1/2}
 \end{pmatrix}\otimes\mathbf1.
 \tag{9}
\]

Direct multiplication gives

\[
 (9)^T
 \left[\begin{pmatrix}a&b\\b&a\end{pmatrix}\otimes\mathbf1\right]
 (9)=\mathbf1
 \tag{10}
\]

on all six tangent directions. The exact compact Jacobian is the product
of the two factors (4), evaluated on the two original input links.
At identity that product is `(a^2-b^2)^(-3/2)`. It is not substituted for
the field-dependent Jacobian in the full integral.

For a completely specified compact scalar control, take

\[
 \begin{split}
 &8\left(1-\frac12\operatorname{Tr}U\right)
 +8\left(1-\frac12\operatorname{Tr}V\right)
 +4\left(1-\frac12\operatorname{Tr}(UV)\right).
 \end{split}
 \tag{11}
\]

It is nonnegative on the entire SU(2) pair, vanishes at identity, has
zero first derivative there, and has the full Hessian
`[[3,1],[1,3]]` tensored with the three-dimensional identity. Thus (9)
with `a=3,b=1` gives the exact identity Hessian of the transformed action.
The complete transformed action is (11) evaluated on the three-shear
composition after the two radial maps; it retains all higher terms.

The four center-pair Jacobians are, in input order,

\[
 \begin{array}{c|c}
 (\mathbf1,\mathbf1)&1/(16\sqrt2)\\
 (\mathbf1,-\mathbf1)&2\sqrt2\\
 (-\mathbf1,\mathbf1)&\sqrt2/4\\
 (-\mathbf1,-\mathbf1)&16\sqrt2
 \end{array}.
 \tag{12}
\]

All other gauge links and every Majorana/source coordinate can be left
untouched. The change-of-variables equality then holds coefficient by
coefficient for the entire original source polynomial. No scalar fermion
coefficient is divided out. This is a complete compact control, not a
replacement of the Wilson action by (11).

## 4. Complex parameters and the actual scope of locality

For a real compact input in (1), its denominator can be written

\[
 (1+\operatorname{Tr}U/2)+s^2(1-\operatorname{Tr}U/2).
 \tag{13}
\]

If `Re(s^2)>0`, the real part is at least
`2 min(1,Re(s^2))>0`. Thus the radial map and its Jacobian have an
explicit common pole-free domain for the entire real compact group.
The scales in (9) have this property whenever
`Re(a-b)>0` and `Re(a+b)>0`, with the positive-real square-root branch
continued in those right half-planes. The remaining three shears are
entire and have no such denominator. The specific composition (9) applies
both radial maps first, to real compact inputs. For a different circuit
with later radial maps, their denominators must also be bounded on the
actual intermediate complex images; the condition on the first real
inputs alone does not establish that bound.

Every map uses only its displayed two links and any explicitly supplied
transport path. Its coefficients, inverse, and Jacobian consequently
have genuine finite support. A finite composition has the union of its
actual dependence supports. For an integrand holomorphic on the required
image neighborhood, the usual compact change-of-variables identity
extends holomorphically to this parameter domain by the identity theorem.
Poles of an additional integrand must separately be excluded; a positive
real normalizer alone does not prove that exclusion.

The missing full-lattice task is a quantitatively controlled composition
that treats the actual gauge Hessian, its complete density Jacobian,
and its nonlinear remainder in one common rooted analytic norm. Finite
volume Gaussian elimination alone does not supply uniform supports or
uniform constants. Nor is a generic scalar block of the actual Hessian
assumed to have the special form used in (9).

## 5. Why a generic complex Cayley whitening fails

The exact scaled Cayley chart would instead set, link by link,

\[
 U=\frac{(1-g^2|u|^2/16)\mathbf1+i g\,u\cdot\sigma/2}
           {1+g^2|u|^2/16},
 \qquad
 dU=\frac{g^3}{16\pi^2}
       \frac{d^3u}{(1+g^2|u|^2/16)^3}.
 \tag{14}
\]

For real `u`, this represents the complete compact Haar integral on a
fixed real Euclidean domain. The complex continuation uses the bilinear
square `u·u`, not a conjugated absolute square.

A tempting claim would make an arbitrary complex whitening substitution
`u=T phi` in (14) and use positivity of the Hermitian part of `T^T T`
to exclude all linkwise poles. The following full two-link matrix
disproves that claim for every `0<epsilon<1`:

\[
 T=\begin{pmatrix}1&i\epsilon\\i\epsilon&1\end{pmatrix}
       \otimes\mathbf1,
 \qquad
 \operatorname{Re}(T^TT)=(1-\epsilon^2)\mathbf1>0,
 \qquad \|T-\mathbf1\|=\epsilon.
 \tag{15}
\]

Take the first full tangent vector to be zero and the second to have
length `4/(g epsilon)` in any fixed Lie-algebra direction. Its first
output vector is `4i/g` in that same direction. Thus its first link has

\[
 \boxed{\quad 1+\frac{g^2}{16}\left(\frac{4i}{g}\right)^2=0.\quad}
 \tag{16}
\]

All remaining coordinates can be present with identity transformation.
This is an allowed field configuration in the full domain, not a removed
mode. The pole occurs arbitrarily near the real whitening matrix in
parameter space. Global quadratic accretivity therefore cannot justify
a fixed-real-contour analytic Cayley integral after generic complex mixing.

The exact compact maps (1),(6) avoid this particular pole by performing
mixing directly on the group. They do not establish the missing
full-lattice estimate in section 4. No C12 or C13 points follow from these
local transformations or from this obstruction alone.

## 6. Exact algebraic verification

`verify_compact_whitening.py` checks normalized Haar density, radial
inverse and Jacobian identities, full quaternion multiplication,
all six tangent directions, every entry of the whitened Hessian,
all four center-pair Jacobians, and the complete six-dimensional
accretive Cayley counterexample by exact symbolic arithmetic.
Its certificate does not assert a full Wilson reference theorem.
