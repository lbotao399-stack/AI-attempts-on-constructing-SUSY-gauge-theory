# Independent review of the quantitative complete-current supplier

28 November 2026 UTC. Human operator: Li Botao. Reviewer: ChatGPT,
GPT-6 Astra Pro, `/root/acceptance_audit`. Reviewed author:
ChatGPT, GPT-6 Astra Pro, `/root/integrated_tuning`.
Input commit: `a539cdbd386742764ec36ba1e963eb8bededdca7`.

**Decision:** accept the complete original physical short-time current
lower bound, both closed inverse-form upper bounds, and the complete
short-time source-energy estimates in
`../integrated/complete_current_short_time_lower_bound.md`.
The reviewed proof SHA-256 is
`31c10f08c89bc44994d7b432a8258701414461ebb832a3abc5acd49afec59153`.

These are actual original-model bounds for every admitted volume and
mass with `beta>=1`, not a fixed-field or finite-Fock substitute for the
physical theorem. They do not orient the original mixed Ward readouts
and do not complete a B08.3 acceptance child.

## 1. Complete canonical normalization and physical test vectors

The full canonical density is the exact product of the two pairing
exponentials and the complete complementary-minor factor. For the state
with all `6N^3` canonical modes occupied, its bra annihilates every
nonconstant annihilation term and its ket annihilates every nonconstant
creation term. The complementary-minor factor on that state is exactly
one. Consequently the filled-state diagonal density coefficient is one,
the coherent annihilation row into that bra vanishes, and the coherent
creation row between that bra and a one-hole ket has exactly the
original canonical coefficient.

This statement uses matrix elements of the full density, including all
pairing terms. The adjoint full-source vector retains all higher-hole
terms. The chosen auxiliary test naturally pairs only with its one-hole
terms; those other terms are still present in every norm estimate.

The fully occupied state is gauge invariant because each adjoint color
rotation has determinant one. The two test-vector families in section 3
are therefore in the unchanged physical space: the full density factors,
convolution, source and magnetic CAR polynomial are gauge covariant or
gauge invariant as appropriate. Their complete current operator is
unchanged.

The canonical hopping powers cancel exactly as stated: the outer factors
contribute `3N^3` each and the middle source contributes `6N^3`, against
the original prefactor of power `-12N^3`. The retained scalar potential
has precisely `3N^3` spatial plaquettes.

## 2. The positive overlap and its electric cancellation

I independently multiplied the full four-spinor Clifford blocks with
the complete coherent creation map. The magnetic contraction gives
`2` times the complete sum of the squared original magnetic curvature
coefficients. The electric–magnetic contraction is exactly
`-2 epsilon_(ik ell)` in the author's frame. Both coherent input
positions and all four output positions participate in this calculation.

The full anticommutator then gives the derivative of the entire scalar
weight `v(K v^(1/2))^2`. Haar integration by parts moves that derivative
onto the full magnetic clover coefficient. Every surviving spin
contraction has `ell` distinct from `i,k`, and all four leaves of the
original `(i,k)` clover use only directions `i,k`. Hence
`D_ell^j F_(ik)^j` vanishes by exact link support. This calculation
does not invoke a Bianchi identity or a fermion equation of motion.

In particular, derivatives of the full density are retained before the
filled-state matrix element is evaluated; their selected coefficient
vanishes because that full complementary-minor coefficient is constant,
not because the density derivative was dropped. This proves the exact
positive overlap (10).

## 3. Full-volume lower bound and both Cauchy inequalities

At the stated real link centers, the off-base link enters exactly one
of the original four clover leaves. Its color coefficient is
`sin(1/(16 sqrt(beta)))/2`. The complete four-leaf Lipschitz loss is at
most `8/(1024 sqrt(beta))`; subtracting it from the sine lower bound
leaves `1/(128 sqrt(beta))`. Thus the full positive magnetic sum is at
least `1/(8192 beta)` throughout the chosen balls.

The three independent all-link integrations are the outer integral and
the two complete convolutions in its squared scalar factor. They retain
exactly `9N^3` ball measures. I checked the weight and measure calculation:

\[
\frac38+2\left(\frac3{16}+\frac3{128}\right)<3,
\qquad
\frac{(1/1024)^3}{24}>2^{-36},
\]

\[
(8192\beta)^{-1}e^{-3N^3}
(2^{-36}\beta^{-3/2})^{9N^3}
\ge e^{-340N^3}\beta^{-15N^3}.
\]

This restriction is used only for a positive auxiliary integral lower
bound. It is not an altered physical gauge measure.

The magnetic test is multiplied by one full convolution before an
inverse half convolution is used. The complete weighted link estimate
on each of the four distinct links of a clover leaf gives the bound
`2^42 N^6` for the sum of its inverse-half squared norms. This proves
the needed quadratic-form domain for those actual test vectors. It does
not apply an inverse convolution to an arbitrary smooth function.

The first Cauchy inequality uses this bound and the positive overlap to
bound the complete convolution quadratic form of the full adjoint source
vector. The second uses the two entire physical test-vector families and
the Hilbert–Schmidt norm of the unchanged current. Their exact costs are

\[
4\cdot340+40+120=1520,\qquad
2\cdot42+24=108,
\]

which give

\[
\sum_a\|T_{\chi_a}\|_2^2
\ge2^{-108}N^{-18}e^{-1520N^3}\beta^{-60N^3}
\ge e^{-2000N^3}\beta^{-64N^3}.
\]

Every inequality is uniform on the original cap and uses `beta>=1`.

## 4. Upper bounds and inverse-form domains

Both pairing factors and their inverses are bounded by `e^(9N^3)`;
the complete complementary-minor eigenvalues lie between
`2^(-6N^3)` and `8^(6N^3)`. These imply both full density bounds
`e^(40N^3)`. The inherited full relative derivative then pays every
derivative of the density.

For the direct kernel, the original bounded clover expression retains
all temporal and magnetic leaves. Its complete row bound
`72N^3 e^(80N^3)`, followed by the full Fock dimension `2^(6N^3)` and
all four outputs, gives the upper bound `e^(200N^3)`.

For the inverse form, factor the full current as the product of
`M_g K^(1/2)` and `K^(1/2) (full middle expression) K M_g`. The left
polar decomposition of the first factor is the square root of the
actual transfer followed by a unitary, with exactly that order.
Injectivity and dense range justify the full unitary. The second factor
is Hilbert–Schmidt by the complete derivative-kernel bound. Therefore
the closed composition with `T^(-1/2)` exists and has exactly that
Hilbert–Schmidt norm. The `e^(200N^3)` estimate follows without using
the global norm of an inverse multiplication weight.

The complete coherent adjoint makes the other inverse-form sum equal.
Jensen in the complete positive source trace then gives the exact energy
price `N^3(2240+64 log(beta))` on either side, because
`40+200+2000=2240`.

## 5. Independent finite replay and scope

I read the final portable checker and replayed

```text
python3 -B /workspace/scratch/453a03029434/tuning_completion_20261128/integrated/verify_complete_current_short_time_bound.py --check
```

It passed **5 scientific groups and 389 exact assertions**, and the
saved receipt matched the independent replay. The full 64-state density
fixture retains all six modes and nonzero pairing terms. Its two
naturally zero test-vector rows are checked as the result of the fully
occupied state, while all four original rows remain in every contraction.
The other groups check the complete clover paths, constants, and six
immutable copied source files. The checker no longer depends on an
external workspace path; its registry and each source Git blob and
SHA-256 are checked.

The finite fixture is auxiliary algebra. The arbitrary-volume analytic
proof above is the physical statement; no full physical `N=36` gauge
integral has been evaluated.

I did not author this supplier. My source-energy interpolations and the
joint potential comparison use it as an input and are separately
reviewed; they are not independently self-certified in this review.
The resulting complete-current control does not by itself compare the
mixed electric insertion with the full current, prove all ordered Ward
defect estimates, establish an integrated numerator sign, exclude the
actual common zeros, or construct the required regular masses. No
acceptance condition or score changes.
