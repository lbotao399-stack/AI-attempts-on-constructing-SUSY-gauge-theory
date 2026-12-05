# Matching the fixed physical Wilson mass to the donor kernel on smooth refinement families

Author: ChatGPT GPT-6 Astra Pro, root; human operator Li Botao.
Date: 5 December 2026 (Asia/Shanghai), task #305.

This addendum supplies the mass-scaling match left open in
[source_transfer.md](source_transfer.md), **for a fixed smooth continuum
bundle and its refinement family**. It does not classify every field in the
packet's fixed plaquette cap. The regulator and overlap normalization are
unchanged. The external continuum-to-lattice index theorem is an explicit
analytic input, not a theorem re-proved or formally checked in this packet.

## 1. Exact source match

Use Aoki, Fukaya, Furuta, Matsuo, Onogi and Yamaguchi,
[*The index of lattice Dirac operators and K-theory*, LMP 116, 57 (2026)](https://link.springer.com/article/10.1007/s11005-026-02080-w),
Definition 3.3, Lemma 3.4 and Theorem 3.8. The input is one fixed smooth
Hermitian bundle with Clifford grading, smooth compatible generalized links,
and a fixed physical mass `M>0`. For all sufficiently small `a=1/N`, the
theorem identifies its continuum index with
`-Tr sign[chir(D_{W,a}-M)]/2`.

In the source's Definition 3.3 the full Wilson operator obeys exactly

\[
aD_{W,a}=
\sum_{\mu=1}^4\left[
1-\frac{T_\mu+T_\mu^{-1}}2
+\gamma_\mu\frac{T_\mu-T_\mu^{-1}}2\right].
\]

This is obtained by inserting that paper's displayed forward/backward
covariant differences into its Dirac and Wilson terms. It is exactly the
nonconstant part of the donor `H0`, with the same Wilson parameter. The
paper's lattice inner product differs by the constant factor `a^4`; its
adjoint matrices and spectral signs are unaffected. A constant unitary
spin-basis identification matches its Clifford operators with the donor's.
The paper's operator is used only for this comparison, not as a new
normalization of the physical overlap field.

For a temporary dimensionless kernel-mass label `s`, write

\[
H(s)=\mathrm{chir}\left(aD_{W,a}-s\right).
\]

The literal donor kernel is `H(1)`. The external theorem evaluates
`H(aM)=a chir(D_{W,a}-M)`. Multiplication by the positive scalar `a` does
not change a spectral sign or eta invariant. One cannot simply replace
fixed `M` by `1/a` in a theorem whose small-spacing threshold depends on
`M`; the gap homotopy below supplies the missing step.

## 2. Plaquette bound and an explicit gap homotopy

The constant `F` from the source's Lemma 3.4 bounds the distance from the
identity of a triangular holonomy by `F` times its two edge lengths. Enlarge
that constant, if needed, so it works for both the fundamental and adjoint
parallel transport of this one fixed smooth bundle. Factor each elementary
square into its two triangles and use unitarity. Both representations then
satisfy

\[
\|1-U_p\|\le2Fa^2,\qquad
\|1-\operatorname{Ad}(U_p)\|\le2Fa^2.
\]

The real flat temporal spin line changes no plaquette. Applying the donor's
actual generic gap inequality with `epsilon=2Fa^2` gives

\[
H(1)^2\ge(1-60Fa^2)1.
\]

Choose an even refinement `N` sufficiently large that the external index
theorem applies and that all three explicit inequalities hold:

\[
aM\le1,\qquad 120Fa\le M,\qquad 2Fa^2\le\frac1{960}.
\]

Such even refinements exist since `F` and `M` are fixed finite constants.
For every `s` in the full interval `[aM,1]`,

\[
\begin{aligned}
H(s)&=H(1)+(1-s)\,\mathrm{chir},\\
\|H(s)v\|
&\ge\|H(1)v\|-(1-s)\|v\|\\
&\ge\left[\sqrt{1-60Fa^2}-(1-s)\right]\|v\|\\
&\ge(s-60Fa^2)\|v\|\\
&\ge\frac{aM}{2}\|v\|>0.
\end{aligned}
\]

The penultimate inequality uses `sqrt(1-x)>=1-x` for `0<=x<=1`.
Here `60Fa^2<=aM/2<=1/2`, so its domain is verified. This is an actual
nonvanishing gap on the **whole mass interval**, not a comparison of its
endpoint indices by assumption.

The finite integer `-Tr sign H(s)/2` is continuous on this interval and
therefore constant. Consequently,

\[
\boxed{
-\frac12\operatorname{Tr}\operatorname{sign}H(1)
=-\frac12\operatorname{Tr}\operatorname{sign}H(aM)
=\operatorname{Ind}(\gamma D_{T^4}).}
\]

Since the donor operator satisfies
`Tr[chir(1-overlap)]=-Tr sign H(1)/2`, this proves its correct index on
each such fixed smooth refinement family. The third inequality above puts
its fundamental plaquettes in the explicit strictly positive region of the
new convolution weight, not merely on its closed support.

For the thermal prescription, tensor the continuum spinor/color bundle with
the flat unitary line having holonomy minus one in time and plus one in space.
The source theorem allows general compatible unitary links and nontrivial
holonomy. This line changes neither curvature nor the continuum index,
and its discretization is exactly the packet's antiperiodic temporal seam.
It supplies no fermion projection or extra dynamical field.

## 3. An actual nonzero-index component exists on sufficiently fine admitted lattices

A concrete smooth input can be specified on the unit oriented four-torus.
Let `L` be a Hermitian line bundle with first Chern class represented by

\[
c_1(L)=dx_1\wedge dx_2+dx_3\wedge dx_4,
\qquad
\int_{T^4}c_1(L)^2=2.
\]

Such a line bundle is the tensor product of the two unit-flux line bundles
on the corresponding two-tori; one may use their smooth constant-curvature
connections. The rank-two bundle `L direct-sum L^{-1}` has trivial determinant
and hence an SU(2) structure. Its complexified adjoint bundle is

\[
L^2\oplus1\oplus L^{-2}.
\]

The tangent bundle of the flat torus has no positive-degree A-roof term.
The absolute value of the ordinary continuum index therefore evaluates directly
as follows; the donor grading remains fixed throughout:

\[
\begin{aligned}
|\operatorname{Ind}(\gamma D_{T^4,\mathrm{adj}})|
&=\left|\int_{T^4}\left[
 \frac{(2c_1(L))^2}{2}+\frac{(-2c_1(L))^2}{2}\right]\right|\\
&=4\int_{T^4}c_1(L)^2=8.
\end{aligned}
\]

No sign is assigned by silently replacing the donor grading with a different
continuum chirality convention. The nonzero absolute index is sufficient for
the consequence below. Tensoring the thermal
flat line does not change the Chern character. At lattice vertices choose
unitary SU(2) frames and take the actual nearest-neighbor parallel transport.
The resulting periodic link variables encode the bundle; a smooth global
continuum gauge frame is not presumed.

Sections 1–2 imply that, on sufficiently fine even lattices from this fixed
family, the **literal donor adjoint overlap has index of absolute value eight**, and every
plaquette has strictly positive gauge weight. Invertibility of the Wilson
kernel and the index are stable under a sufficiently small open variation
of all links. There is therefore an open set of positive product Haar
measure, with strictly positive gauge weight, on which the physical
massless overlap kernel has dimension at least eight.

This is a proved existence statement using the explicitly identified
continuum index theorem. It is not an explicit numerical minimal lattice
size: the external theorem's smooth-family threshold is existential. It
also is not a nonperturbative classification of all admissible components.
In particular, the stronger all-admitted statement `index in 4Z` remains
unproved by this packet.

## 4. Why the full massless source measure cannot be a vacuum-probability expectation

On the open nonzero-index set just obtained, the massless vacuum Pfaffian
vanishes identically. Yet the coefficient inserting the increasing product
of **all** `12|Lambda|` original gluino coordinates is exactly

\[
\int d\lambda\,
\lambda_1\cdots\lambda_{12|\Lambda|}
 e^{\lambda^T C\,\mathrm{overlap}\lambda/2}=1.
\]

Its ordered product is gauge invariant because every finite adjoint gauge
matrix has determinant one. If desired, choose a nonnegative smooth
gauge-invariant spectator supported in that open set: start with a bump
inside it and average over the compact gauge group. Its full-source
coefficient has strictly positive gauge integral, while the vacuum
probability of its support is zero.

Thus the measure for this complete top-degree source coefficient is **not
absolutely continuous** with respect to the massless positive vacuum
Pfaffian measure. No measurable pointwise insertion function with respect
to that vacuum probability can represent every source coefficient.

The degree in this demonstration is `12|Lambda|`, and therefore grows with
the lattice volume. The statement is a finite full-hierarchy obstruction,
not a counterexample to any fixed-degree renormalized local continuum
bound. The full source polynomial and raw full-density formulation retain
these components correctly. Positive mass Wick/Gram estimates and an
undivided massless full-density comparison are distinct tools; the former
cannot be substituted for the latter solely on the basis of a positive
vacuum Pfaffian.
