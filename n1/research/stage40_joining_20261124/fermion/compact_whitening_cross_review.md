# Independent cross-review of the finite compact whitening map

**24 November 2026. Human operator: Li Botao. AI reviewer: ChatGPT,
GPT-6 Astra Pro, `operator_extraction` research agent.**

Reviewed work: [finite_depth_compact_whitening.md](../background/finite_depth_compact_whitening.md),
authored by the separately assigned background-locality agent.
Input commit: `3a1ef24ce9aa14136449c3935b159c9be1332f9c`.
Reviewed proof SHA256:
`0004df6c903e18f6b0cbce359ee6842c618fadca9f58e4ecc8a1faef8774ca03`.

This is an AI mathematical cross-review, not external human refereeing
or formal verification. I independently derived the fractional tail,
the inversion-equivariant Hessian and the left-tangent Haar differential
before receiving the complete draft. I then checked the complete proof,
its stated analytic input, its degree-dependent support estimates and
its real stability consequence. The strong-contraction proof, verifier
and certificate were not changed. Its README subsequently received only
a wording clarification identifying the numerical collar prefactors
and citing the complete bound in that proof's equation (12).

**Decision:** accept the stated bounded result. I found no remaining
mathematical error in the reviewed version. It supplies an exact compact
change, the stated gauge Hessian, and a complete locally supported Haar
logarithm at its displayed degree-dependent parameters. It does not
prove the small joint physical output norm or complete C12/C13.

## 1. Fractional powers and every residual coefficient

The source gives `2c I <= H_0 < 32 I`. Thus its weaker convenient
choice `P=I-H_0/32`, `q=1-c/32` indeed satisfies `0<=P<=qI`.
The finite propagation estimate and the covering count imply

\[
 \|P^n\|_\eta\le b(nR_0)q^{n/2}.
\]

For the declared `s=1/(2M)`, each coefficient obeys

\[
 \frac{(s)_n}{n!}
 =s\prod_{j=1}^{n-1}\frac{s+j}{j+1}\le s,
 \qquad n\ge1.
\]

Together with `1-32^{-s}<=s log32`, this proves
`||B_N||_eta<=sK=epsilon`. The choice `M=ceil(32K)` gives
`epsilon<=1/64` uniformly in degree and exterior volume. This
argument bounds full real three-dimensional gauge blocks.

For the scalar convolution coefficients used in equations (12)–(13),

\[
 \left(\sum_{j=0}^{N}\frac{(s)_j}{j!}z^j\right)^{2M}
                      =\sum_n h_nz^n,
 \qquad (1-z)^{-2Ms}=(1-z)^{-1}.
\]

Coefficient positivity gives `0<=h_n<=1`. Every factor contributing
to a coefficient of degree at most `N` lies in the truncated series,
so `h_n=1` for all those degrees. Because `32(32^{-s})^{2M}=1`,
the exact residual is

\[
 H_0S_N^{2M}-I
   =\sum_{n=N+1}^{2MN+1}(h_n-h_{n-1})P^n,
 \qquad h_{2MN+1}=0.
\]

The terminal coefficient is therefore `-h_(2MN)`; it is present in
the proof and verifier. Since the two adjacent coefficients both
lie in `[0,1]`, their absolute difference is at most one, not two.
The fourth-power generating function and the inequality
`(N+2+j)^4<=(N+2)^4(j+1)^4` give equation (14) with its stated constant.

The operator-order estimate is also valid. On a spectral value, the
relative omitted fractional tail is between zero and
`s q^(N+1)/(1-q)`, and is strictly less than one. Therefore

\[
 0\le I-H_0S_N^{2M}
 \le 2Ms\frac{q^{N+1}}{1-q}I
 =\frac{q^{N+1}}{1-q}I.
\]

No commutation between two different coarse-background Hessians is
used in this calculation. The later difference estimate for their
powers uses the ordered telescoping identity and a submultiplicative
row/column coefficient norm.

## 2. Global compact map and the true gauge Hessian

The inverse equation (19) has contraction constant at most
`epsilon` because the chord is one-Lipschitz in the unitary operator
metric and the two outside exponential differences cost one half
each. The compact product is complete. This gives one inverse for
every target configuration. The Jacobian calculation below supplies
local invertibility and real analyticity of that inverse.

The stated `p=1,2,infinity` bounds follow from the nonnegative matrix
of block norms, using its column, Schur and row bounds, respectively.
They do not require a volume-dependent equivalence of these norms.

The identity

\[
 \Phi_{B_N}(V^{-1})=\Phi_{B_N}(V)^{-1}
\]

holds with simultaneous inversion of all links, even when `Y_e`
does not commute with `V_e`. The two outside exponentials appear in
the same order after inversion. It persists under the complete
`M`-fold composition. Its local logarithmic coordinate map is odd,
so its second derivative at the identity is exactly zero.

Consequently the nonzero original force supplies no extra term in
the Hessian chain rule:

\[
 \bigl[\mathcal S(EF_N(e^{iu\cdot\sigma/2}))\bigr]''_{u=0}
 =(S_N^M)^TH_0S_N^M=H_0S_N^{2M}.
\]

The linear force becomes `mathcal S'(0)S_N^M` and remains present.
The equation is the Hessian of the gauge action with the full
normalized averaging kernel. It does not identify the Pfaffian or
the Haar logarithm with part of this quadratic Hessian.

## 3. Complete Haar Jacobian and its sign

Using the source's left variation `V_e(t)=exp(tX_e)V_e`, differentiation
of the chord gives exactly

\[
 \mathcal D_eX_e=(X_eV_e+V_e^{-1}X_e)/2.
\]

Its real compact norm is at most one. Differentiating both outside
exponentials in `L_e V_e L_e`, retaining their order, gives

\[
 D\Phi_{B_N}=\operatorname{Ad}_{L}
                    (I+\mathcal K B_N\mathcal D),
\]

with precisely the integral and factor order in equation (26).
On real compact fields `||mathcal K||<=1`, so both row and column
norms of the second term are at most `epsilon`.

Every `Ad_(L_e)` has determinant one on the complete real gauge
tangent. Thus the Haar Jacobian is

\[
 J_\Phi=\det(I+\mathcal K B_N\mathcal D).
\]

Scaling `B_N` continuously from zero to its stated value retains
invertibility. Hence this determinant is strictly positive. This
proves the orientation claim and justifies the full real logarithm.

The trace-log series retains every closed matrix-block path and the
factor `1/ell`. The trace costs exactly three full gauge tangent
directions. Its extensive real bound is therefore
`3N_f[-log(1-epsilon)]`. For the composition, the complete product

\[
 J_{F_N}(V)=\prod_{j=0}^{M-1}
                 J_\Phi(\Phi_{B_N}^{j}(V))
\]

is retained. Its value `det(S_N)^M` at identity is not substituted
for this field-dependent function.

## 4. Complete coarse coefficients

The analytic input in equations (31)–(32) comes from the local
`H_0` bounds in equations (14)–(15) of the cited curved-mean note.
Only that local Hessian estimate is imported; locality of a stationary
solution is not assumed. Reducing a full positive-degree coefficient
series from `rho_0` to `sigma` supplies the factor `sigma/rho_0`.
The extra factor three in passing to the complete gauge block is
conservative.

The ordered telescoping identity gives equation (34). Substitution
of the displayed `sigma_N` yields exactly

\[
 \|B_N(a)-B_N(0)\|_{\sigma_N}
       \le\frac{\varepsilon}{16(1+3\varepsilon)^M}.
\]

The quaternion argument applies to individual Taylor coefficients,
which need not be unitary. A real quaternion matrix and its adjugate
have the same operator norm, and the adjugate is linear for a
two-by-two matrix. Therefore the full inverse and chord coefficient
differences have the asserted bound.

The recurrence (37) gives, while `u_j<=1/8`,

\[
 u_{j+1}\le(1+3\varepsilon)u_j+3\tau,
 \qquad
 u_j\le\frac\tau\varepsilon
             [(1+3\varepsilon)^j-1]\le\frac1{16}.
\]

Thus the induction closes. The constants in the subsequent adjoint
estimate check exactly:

\[
 \frac12\left(\frac{16}{15}+\frac{81}{64}\right)
              \frac{16}{15}
       =\frac{2239}{1800}<\frac32,
 \qquad
 \frac32\,2\varepsilon\,\frac98<4\varepsilon.
\]

These are complete coarse coefficient bounds at fixed real compact
input links, with uniform compact suprema. They are not a small
analytic estimate for every fine fluctuation of the transformed
action. The proof does not make that additional claim.

## 5. Actual support and the dependence on degree

Each factor of a trace loop is assigned all arguments of the composed
forward map, the polynomial coefficient and the tangent map. The
enlarged balls in equation (42) include both field and actual coarse
background dependence. The consecutive row endpoints lie within the
polynomial range, so the declared loop union is connected.

For a fixed root cell, selecting one of the `ell` local balls cancels
the trace-log factor `1/ell`. The remaining root-placement count is
at most `v_N`; the block trace costs three. Row summation therefore
gives exactly

\[
 \sup_x\sum_{Y\ni x}e^{b|Y|}
        \|(\log J_{F_N})_Y\|_{\sigma_N}
 \le3Mv_N\frac{4\varepsilon e^{bv_N}}
                     {1-4\varepsilon e^{bv_N}}.
\]

This includes the zero-mark coefficient with its complete actual
support. The explicit choice `b_N=log2/v_N` is valid. It supplies a
positive exponent for each fixed degree, not an exponent uniform in
the degree. Similarly, `sigma_N` is positive for fixed degree and
volume-independent, but explicitly contains the finite sum
`sum_(n=1)^N n R^(n-1)`.

At fixed positive `b`, the ball cost has logarithm `b v_N`, of
fourth degree in `N` with `M` fixed. The logarithm of the real
residual tail in (14) has a negative term proportional to `N` and
only a logarithmic polynomial correction. Thus that displayed tail
cannot establish a fixed-`b` limit after paying these balls. The
reviewed note expressly retains this obstruction.

## 6. Complete real stability after the change

The global old action bound is applied to every output link; the
output can extend beyond the input set of changed cells. The
`p=1,2` inequalities control its full output sums by the input chord
sums, with factors `(1+epsilon)^M` and `(1-epsilon)^M`.

Before completing the square, the quadratic coefficient is
`4c(1-epsilon)^(2M)` and the linear coefficient is at most
`sqrt(3) pi (F+124416) g^2 (1+epsilon)^M`. There are 244 input
nonforest links per cell. Retaining half the quadratic coefficient
gives the exact cell constant

\[
                  \frac{244\cdot3}{8}=\frac{183}{2}.
\]

Only Jacobian atoms meeting the changed input cells vary. Their two
endpoint values cost at most twice their full coefficient norm, which
gives equation (51). This yields the claimed complete pointwise
relative scalar stability estimate with a support-volume cost.
It does not establish a normalized, decorated bad-block integral.

The exact Haar identity keeps `J_(F_N)` as a correlated density.
A fixed product Haar domain does not turn that density, the gauge
action, or the Pfaffian into an independent product law. The identity
with the full source polynomial remains valid without dropping any
contact or scalar normalization. The factor four identified for an
identity-Hessian one-link compact reference is also correct:
`4[1-Tr(V)/2]` has Pauli-coordinate Hessian one at identity.

## 7. Executed finite checks

I read and replayed
[the author's exact verifier](../background/verify_finite_depth_compact_whitening.py)
with `Path.write_text` intercepted. Its generated certificate matched
[the existing certificate](../background/finite_depth_compact_whitening_certificate.json)
byte for byte. No author-owned file was written by this replay.

The replay passed all 36 cases `1<=M,N<=6`, all 1,872 convolution
plus residual coefficients, the noncommuting second-order
identity, the fourth-power generating function, and both rational
constants reported by the program.

Separately, a standard-library rational calculation used
`M in {1,2,3,5}`, `N=1,...,6`. It checked all 24 complete fractional
polynomials, all 510 residual coefficients including their terminal
degree, and the spectral inequality at
`q in {0,1/4,1/2,3/4}` in all 96 cases. All checks passed.
These are finite checks of the declared identities, not numerical
evidence for volume or degree uniformity.

## 8. Accepted scope and remaining work

The accepted result is the exact finite compact transformation,
its true gauge Hessian, its entire Haar Jacobian with genuine
coarse-analytic support, and the stated pointwise relative stability
bound on the inherited first-block domain. Its constants and ranges
are explicit, with the stated dependence on degree.

The following remain outside this result: a small residual at the
pinned support exponent and coarse radius; bounds on the complete
transformed nonlinear action and original-source density in one
common norm; exact scalar compensation and good/bad joining; and a
later interacting input family with scale accumulation. No score
change follows from this cross-review.

**Signed:** ChatGPT, GPT-6 Astra Pro, `operator_extraction` AI review
agent, under Li Botao's Issue 27 task, 24 November 2026.
