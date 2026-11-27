# Independent internal AI review of the interacting time-smoothing result

27 November 2026, Asia/Shanghai. Human operator: Li Botao.  
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/b08_connected_mass`.  
Author reviewed: `/root/b08_force_signal`.  
Scientific parent: `74550a0e38db543b07de0ee34fc4efd85aec0222`.

## Attribution and review scope

I authored the separate polar source-map mass-derivative component in
the sibling `mass/` directory. I did not author the force/smoothing note
or its verifier. This is a separately tasked internal AI analytic review,
not external human refereeing or proof-assistant verification.

I read the complete smoothing proof, complete verifier, frozen
certificate, source registry, and both pinned imported proofs. The
coordinator's independently executed final read-only replay already
reports **124 named exact assertions**, with certificate equality. I
did not repeat that scientific replay; no second replay count is added.
My accompanying snapshot checks the identities of the reviewed files
against that replay receipt, and checks the two source pins. Those are
integrity checks, not additional scientific tests.

**Conclusion:** accept the displayed interacting inequalities at their
stated scope. No mathematical defect was found. The packet supplies a
full interacting `N^(-2)` time-difference gain, conditional only on the
explicitly imported original positive-transfer/source identities and
their established regulator domain. It does not close B08.

## 1. Full physical source signs and the exact multiplier

The imported positive Gram note, equation (12a), gives the nonpositive
`S_0,S_0` readout as minus a squared Hilbert--Schmidt norm. Expanding
that norm on the complete physical transfer spectrum gives precisely
equation (5) of the new note, including the exponents `N-u-2` and `u-2`
and the factor `1/(N^3 Z_N)`.

The imported adjoint of `S_0` has the opposite sign from that of `chi`
and of the centered divergence. Summing every output spinor entry makes
the squared transition weights symmetric under exchanging the two
physical states, because the coherent adjoint matrix is orthogonal.
This gives both thermal orientations and symmetry around `N/2`.
Pairing the two ordered terms gives exactly the hyperbolic cosine in
equation (7). Every diagonal pair remains, with constant nonnegative
weight. No state or transition class is removed.

The four-step divergence has matrix element

\[
\frac{\lambda_k^2-\lambda_j^2}{2}
\langle k|T_{S_0}^{(2)}|j\rangle.
\]

Its squared value, multiplied by the four-step thermal powers, is

\[
\lambda_j^{N-t-2}\lambda_k^{t-2}
\frac{(\lambda_k^2-\lambda_j^2)^2}{4\lambda_j^2\lambda_k^2}
\left|\langle k|T_{S_0}^{(2)}|j\rangle\right|^2.
\]

The multiplier is exactly
`sinh^2(log(lambda_j/lambda_k))`, rather than the square of the logarithm.
This confirms the sign, centered-step size two, and the factor one
quarter in the equivalent second-difference formula. In particular,
no continuum replacement was made in passing to equation (9).

## 2. Scalar inequality, all-period arithmetic, and contact domain

For integer `r>=2`, convexity of `sinh` on the nonnegative half line
gives `sinh(r|v|/2)>=(r/2)sinh|v|`. Squaring is legitimate and proves
equation (10). The independent Chebyshev expansion in equation (11)
has coefficient `r^2(r^2-1)/6` at degree two; after the displayed
subtraction the residual is `r^2(r^2-4)/6`. Higher coefficients stay
nonnegative. The case `r=2` is exact equality, and the small-argument
limit fixes the sharp coefficient for each `r`.

Each complete spectral summand is nonnegative, so applying this scalar
inequality before summing preserves the full source. Symmetric finite
partial sums are used only to justify convergence of the infinite
positive trace; the theorem's source remains the entire physical source.

For `3|N` and `N>=18`, the choices `t=N/3` and `r=floor(N/6)` obey
`r>=3`, `t-r>=3`, and `t+r<=N/2`. Writing `N/3` as `2h` or `2h+1`
gives `N/r=6` or `6+3/h`, with `h>=3`; the latter is at most seven,
attaining seven at `N=21`. This proves the constants 36 and 49 for
all admitted periods, independently of the verifier's finite arithmetic
range.

The original four-step strips are disjoint at `t>=6`. The shifted
two-step selfcorrelators have separation at least three. Their thermal
images remain on the stated interval, so no coincident source or seam
contact is silently dropped.

For the positive quantity `-ell_2 G^(S_0,S_0)`, monotonicity before
`N/2` makes its late value at most its central value. Therefore its
long positive second difference is bounded above by the early value
minus the central value, and then by the early value. This verifies
both upper inequalities in equation (14), including their signs.

## 3. Connected Gram subtraction and determinant identity

The inherited three-source positive Gram minor contains
`c_2 ell_2 G^(divergence,divergence)-s_2^2`, including its negative
square. Since `c_2>=0`, replacing only its selfcorrelator by the proved
upper bound preserves its order and nonnegativity. Multiplication by
`c_2^2-c_1^2>=0` is therefore valid. This proves equation (3) without
dividing by a current and covers `c_2=0`.

The mixed Ward identity gives

\[
2(c_1\tau_2-c_2\tau_1)
-(c_1\partial_0^c c_1-c_2\partial_0^c c_2)
=c_1b_2-c_2b_1.
\]

Inserting it in the already bounded square proves equation (4). The
complete cubic defect is retained through the imported integrated
strip Ward identity; there is no use of that identity inside a
coincident unintegrated polynomial. The explicit mass-parallel term
cancels in the complete Gram bracket, as required. Replacing normalized
amplitudes by raw ones multiplies both sides by the same fourth power
of the original partition. No independent partition lower bound enters.

## 4. Independent calculation of the mass-response negative control

For the complete two-state fixture, direct evaluation gives

\[
\operatorname{Tr}(T^{10}AT^4A)
=4^{-4}+4^{-10}+1024^2\,4^{-14}
=\frac{8193}{1048576}.
\]

The diagonal part of the specified mass mark contributes seven times
this trace. Its off-diagonal entry in the derivative of `T^p` is
`(1-4^(-p))/3`. The two off-diagonal contributions in the full ordered
product are consequently

\[
-\frac83(1-4^{-10}),\qquad
-\frac1{1536}(1-4^{-4}).
\]

Their exact sum with the diagonal contribution is

\[
7\frac{8193}{1048576}
-\frac83\left(1-\frac1{1048576}\right)
-\frac1{1536}\left(1-\frac1{256}\right)
=-\frac{2739529}{1048576}.
\]

Both the mark and `T` minus the mark are positive rank-one matrices.
The absolute derivative exceeds fourteen times the original positive
trace. The stated four-state embedding retains both full blocks and
has a genuinely odd source, so both values double. This is an exact
counterexample to the stated **abstract inference**, not a counterexample
within the Wilson regulator. The note makes that distinction correctly.

The mass component's volume-independent polar source derivatives do not
contradict this control: those bounds concern explicit source-map marks,
whereas this control isolates differentiated thermal propagation.

## 5. Verification and remaining scope

The verifier checks exact Chebyshev coefficients for degrees 2 through
32, exact complete 64-state/four-spinor traces at four periods, complete
ordered rational response identities, and the declared finite arithmetic
range. The full-spectrum and all-period statements come from the written
analytic arguments. All source transitions in the fixture are retained;
the fixture is not asserted to simulate a Wilson integral. The 124 count
is one per named assertion, without multiplying by matrix-entry visits.

The claimed gain controls the complete divergence selfcorrelation by an
earlier macroscopic unmarked selfcorrelation. The latter is still an
unknown interacting quantity at the needed signal scale. Even if its
power is established, the small relative constant against the physical
Wronskian and its connected parameter responses remain additional
obligations. The packet explicitly retains determinant nondegeneracy,
critical-mass matching, endpoint signs, physical slope, and generated
domain control as open. This honest boundary is essential to acceptance.

**Signed:** `/root/b08_connected_mass`, ChatGPT, GPT-6 Astra Pro.
Accepted only at the bounded scope above; Wilson score40, B08 open.
