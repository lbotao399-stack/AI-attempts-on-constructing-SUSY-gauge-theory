# What the transfer construction gives at negative Wilson bare mass

**24 November 2026. Exact comparison and a remaining C14 obstruction.**

The nonnegative-mass static-charge theorem does not automatically extend to
the signed interval. The calculation below identifies the precise estimate
that transfer positivity alone supplies, and why it is insufficient for the
complete hierarchical source norm.

## 1. A canonical local Fock density with fixed coherent overlap

Use canonical coherent variables, so the temporal hopping overlap is one.
The spatial matrices are

\[
 B_m=(m+4)\mathbf1-\frac12\sum_{i=1}^{3}(T_i+T_i^\dagger),
 \qquad
 A_{\rm can}=\frac{i}{2}\sum_{i=1}^{3}
                 (\epsilon\sigma_i)(T_i-T_i^\dagger).
 \tag{1}
\]

Thus `B_m=B_0+m`, with `1 <= B_0 <= 7`; `A_can` is independent of mass.
There are `6 V_s` complex canonical modes. The exact one-Majorana local
Fock density, obtained from the same coherent integral used in the pinned
transfer proof, is

\[
 F_m^{\rm can}
 =e^{-c^T A_{\rm can}c/2}\,
      \det B_m\,\Gamma(B_m^{-1})\,
       e^{-c^\dagger A_{\rm can}^\dagger(c^\dagger)^T/2}.
 \tag{2}
\]

Here `Gamma` is the complete exterior second quantization already used in
that proof; every occupation degree is included. To check normalization,
`B_hopping=2 kappa B_m` and `A_hopping=2 kappa A_can`, so

\[
 F_\kappa=(2\kappa)^{6V_s}F_m^{\rm can}.
 \tag{3}
\]

This is the local version of the exact full Berezin Jacobian in the
compatibility theorem.

Let `m=-delta`, with `0<=delta<=1/2592`. Diagonalize `B_0` only to calculate
this full operator. On an occupation basis, `det B_m Gamma(B_m^{-1})` is the
product of `b_i+m` over the unoccupied one-particle eigenvalues. Since every
`b_i` lies in `[1,7]`, the ratio to its value at zero mass is a product of
at most `6 V_s` numbers in `[1-delta,1]`. The congruence factors in (2) are
the same at both masses. Therefore

\[
 \boxed{
 (1-\delta)^{6V_s}F_0^{\rm can}
       \le F_{-\delta}^{\rm can}\le F_0^{\rm can}.}
 \tag{4}
\]

No fermion sector or occupied state has been deleted in deriving (4).

## 2. Exact physical and charged trace comparisons

Let `K` be the positive gauge convolution from the transfer construction and
`v` its spatial Wilson multiplication weight. The transfer written there is
`(vF_m)^{1/2} K (vF_m)^{1/2}`. Its nonzero eigenvalues, including
multiplicities, equal those of

\[
 K^{1/2}vF_m^{\rm can}K^{1/2}.
 \tag{5}
\]

Indeed these are the two positive products of an operator and its adjoint.
The equivalence respects every local-gauge representation because all
factors are gauge covariant. Applying (4) to (5), compact positive
min–max bounds each eigenvalue between the corresponding zero-mass
eigenvalue times `(1-delta)^{6V_s}` and that eigenvalue itself.
Taking `N_t`-th powers of those scalar eigenvalues and summing gives, on
both the physical invariant space and every fixed finite static-charge
space,

\[
 \boxed{
 (1-\delta)^{6V}Z_{\rm sector}(0)
       \le Z_{\rm sector}(-\delta)
       \le Z_{\rm sector}(0),\qquad V=V_sN_t.}
 \tag{6}
\]

This uses eigenvalue monotonicity, not a false claim that positive operator
integer powers preserve the Loewner order.

The nonnegative-mass character argument at zero mass gives
`Z_static(0) <= d Z_physical(0)` for an external representation of dimension
`d`. Equation (6) consequently proves the exact signed-mass comparison

\[
 \boxed{
 \frac{Z_{\rm static}(-\delta)}{Z_{\rm physical}(-\delta)}
       \le d(1-\delta)^{-6V}.}
 \tag{7}
\]

The right side is uniform only in a correspondingly narrow mass/volume
regime. For example, if `delta V <= C` and `delta <= 1/2`, it is at most
`d exp(12C)`, since `-log(1-delta) <= 2delta`. For a sequence
`delta_N=c/log N` with fixed positive `c`, the **right side of this bound**
grows without bound on `V=N^4`. This does not prove growth of the actual
partition ratio; it proves that (7) cannot supply the missing uniform
estimate in such a window. No value or asymptotic form of the actual
critical Wilson mass is assumed here.

## 3. Why positivity of the transfer alone cannot remove the loss

The nonnegative-mass character proof uses pointwise nonnegativity of the
fixed-holonomy twisted trace. At negative bare mass that property has not
been established. Positivity of its Haar-integrated physical trace is a
different statement.

There is an exact finite-dimensional SU(2) example demonstrating that the
latter statement alone cannot imply a dimension-only charge bound. This is
an algebraic counterexample to an inference, **not** a replacement for or a
counterexample within the Wilson regulator. Take a Hilbert space carrying
one trivial representation and one adjoint representation. Let the positive
gauge-invariant transfer be one on the trivial representation and a real
number `L>1` on the adjoint representation. Its physical thermal partition
is one. After adjoining one external adjoint representation, the invariant
space contains one copy from adjoint times adjoint, with thermal partition
`L^{N_t}`. This exceeds the external dimension three whenever
`L^{N_t}>3`.

The fixed-holonomy twisted trace is `1+L^{N_t} chi_adjoint(U)`. At a
fundamental matrix `i sigma_3`, the adjoint character is minus one, so the
twisted trace is negative. The missing pointwise sign is exactly the
hypothesis that fails. All operators in this example remain positive and
all Hilbert spaces finite dimensional.

## 4. Coherent temporal routing needs its own operator bound

Even if a suitable signed-mass charged partition comparison were proved,
the spatial square-summation step for actual hierarchical paths would still
need justification. At one slice, gauge coefficient functions commute with
the canonical fermion operators, and the full canonical anticommutation
identity gives the row norm. A path using earlier slices becomes a product
of insertions separated by transfers. Its coefficient cannot be treated as
a commuting function of only the final slice.

The putative rule that arbitrary unitary operator coefficients preserve the
canonical row bound is false. In the complete Fock space of `M` modes,
multiply the `i`-th canonical annihilation operator by the unitary product
of the earlier-mode parity operators. These products cancel the canonical
ordering strings; the resulting operators are the commuting spin-lowering
operators at the `M` sites. Their equal-weight sum, with coefficient-row
Euclidean norm one, has operator norm

\[
 \begin{cases}
 (M+1)/(2\sqrt M),& M\text{ odd},\\
 \sqrt{M+2}/2,& M\text{ even}.
 \end{cases}
 \tag{8}
\]

To verify (8), on the fully symmetric spin subspace the unnormalized sum
has singular values `sqrt(k(M-k+1))`, `k=1,...,M`. Their maximum is
`(M+1)/2` for odd `M` and `sqrt(M(M+2))/2` for even `M`; no other spin
subspace has a larger total spin. Division by `sqrt M` gives (8).
Every original Fock mode remains present. The parity coefficients in this
example are not claimed to be actual Wilson parallel transports. The
example shows why unitarity alone cannot replace a proof of the required
nonlocal transfer insertion norm.

The previous direct-forest source bound had a genuine slice-local
factorization; the nested forest does not. The new conditional-density
proof bypasses this issue at nonnegative mass, but its positive covariant
form contraction fails at negative mass and is not restored by (7).

## 5. The source norm already contains a sign-normalization obligation

For the full original source polynomial, its empty coefficient is the
oriented physical Pfaffian. At any nonnegative source radius, its exterior
norm is at least the absolute value of that coefficient. Therefore the
complete gauge-L1 source norm at negative mass necessarily satisfies

\[
 \frac1{Z_m}\int e^{-S_W/g^2}\|P_m(U)\|\,dU
       \ge\frac{Z_{\rm abs}(m)}{Z_m}.
 \tag{9}
\]

Thus a uniform bound in this declared norm already requires a uniform
average-sign normalization at source degree zero. A bound on selected signed
thermal correlations cannot supply (9) by itself. The local polynomial
conditional estimate does extend to the absolute-Pfaffian ensemble, as
proved in `negative_mass_density_boundary.md`, but leaves this exact ratio
and the negative-mass physical Dirac source bound unproved.

The signed-mass extension of C14 consequently remains open. Equations
(4)–(7) are new exact comparisons; (8)–(9) identify the two distinct missing
interfaces rather than changing the source algebra or normalization.
