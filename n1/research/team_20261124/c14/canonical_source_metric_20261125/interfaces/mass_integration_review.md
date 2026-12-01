# Independent integration review: Ward mass, thermal roots, and source bounds

Human operator: Li Botao. Reviewer and bounded calculation: ChatGPT GPT-6
Astra Pro, separate agent `quartic_reference_review`.
Date: 24 November 2026 (America/Los_Angeles).
Issues: #15 and #14; Wilson–Majorana route, B08/C14 interfaces.
Read-only source pins:

- PR #75: `41bcb5fb6e2d0d1bd3d41528131bc1309b7949ac`.
- PR #76: `eb2eda478c50c07ba5a786666c6a0be128151c60`.
- PR #80: `787fb8827a36e69d3ba0f25cefe5a3112d5ce82f`.
- PR #66 input: `ecf4bf18270a3bc73b8352c063baa08c694e0895`.

This is an independent AI scope review, not external human refereeing or
formal verification. No milestone completion or score change is supported.

## Result

PR #76's finite-period thermal mass roots do not establish the determinant
lower bound, Ward-mass bracket, or nondegenerate Ward response required by
PR #75. PR #80 improves physical source upper bounds on its original source
class; it does not supply those missing lower bounds or signs.

There is nevertheless a direct, unconditional joined bound for the strictly
local magnetic condition of PR #76. At distinct thermal times, for every
positive coupling and `m>-1`,

\[
\boxed{\displaystyle
|G_{p,s}(m,g)|\le\frac1{m+1},\qquad
|\partial_mG_{p,s}(m,g)|\le\frac{30N^4}{(m+1)^2}.}
\tag{1}
\]

The exact mass derivative retains every coincident contact and all original
spinor/color positions. The constant is an upper bound, not an optimal
constant or a lower response estimate. Its volume growth cannot establish
PR #75's H3. The hypotheses and derivation are given next.

## 1. Exact joined derivative bound

Use precisely the strictly local insertion in PR #76,
`n1/research/wilson_thermal_mass_root/local_plaquette.md`: one spatial
12 plaquette at each gluino, equal spatial positions, times `0` and `s`,
and the real spin trace divided by four. The color row is
`-tr_2(h lambda)` with `h=(U_p-U_p^(-1))/2` in the Wilson generators.
Its Euclidean color-row norm is

\[
|h|^2=1-(\operatorname{tr}_{\mathbf2}U_p/2)^2\le1.
\]

Each spin component is a separately gauge-invariant odd insertion, depends
only on spatial links of its own slice, and has row norm at most one.
Multiplication of the second row by the charge matrix in the original
`lambda(0) bar(lambda)(s)` ordering preserves this norm. The complete source
minor, rather than a background inverse at a kernel, defines the correlation.

PR #80 gives operator norm at most `1/sqrt(m+1)` for each such original
linear field. The same-space physical thermal trace bound therefore gives
`1/(m+1)` for each separated two-field component. Averaging its four spin
components and taking a real part preserves that bound. This proves the
first inequality in (1). It holds for `1<=s<N`; the root calculation further
uses `s<N/2`.

The mass insertion from PR #75 is the original complete expression

\[
\Sigma=\frac12\sum_x\lambda_x^TC\lambda_x.
\]

In the unitary coherent row coordinates for the original `lambda`, this
contains six unit-coefficient two-row monomials per site: two spin pairs
times three adjoint colors. Thus there are exactly `6N^4` terms. This is
only a change of the complete row coordinates, with no omitted field.

For any one such term and the two original magnetic rows, the complete
four-row source estimate of PR #80 bounds the normalized coefficient by

\[
\left(\frac2{m+1}\right)^2=\frac4{(m+1)^2}.
\]

If the mass term lies on either insertion time, the coincident polynomial
is mapped as a whole before taking its operator norm. If it lies on a third
time, its two rows are grouped on that slice. The displayed four-row bound
covers both cases. The six color-spin terms of each slice are assembled
into the gauge-invariant mass insertion before the physical trace estimate;
the triangle inequality only bounds this complete slice operator. Individual
colored monomials are not used as intermediate physical insertions.

Summing all sites and retaining all contacts yields

\[
|\langle\Phi\Sigma\rangle_m|
\le\frac{24N^4}{(m+1)^2}
\tag{2}
\]

for each normalized spin component `Phi` entering `G_{p,s}`.

The exact scalar-composite bound in PR #80 gives operator norm at most
`6N^3/(m+1)` on each time slice. Summing its thermal expectations over
all `N` slices gives

\[
|\langle\Sigma\rangle_m|\le\frac{6N^4}{m+1}.
\tag{3}
\]

The canonical rows have no explicit mass dependence before the integral.
The exact response of PR #75 therefore gives

\[
\begin{split}
|\partial_m\langle\Phi\rangle_m|
&=\left|-\langle\Phi\Sigma\rangle_m
+\langle\Phi\rangle_m\langle\Sigma\rangle_m\right|\\
&\le\frac{24N^4}{(m+1)^2}
+\frac1{m+1}\frac{6N^4}{m+1}
=\frac{30N^4}{(m+1)^2}.
\end{split}
\]

The four-component spin average proves (1). All bounds use the original
physical thermal partition function and the full source map. They require
neither a background Pfaffian sign choice nor an absolute-to-signed ratio.
They do not cover electric plaquette rows with temporal link dependence,
general hierarchical transports, or the entire Ward defect by this argument.

For every interval whose lower endpoint is `m_->-1`, (1) also gives the
explicit finite-volume Lipschitz bound

\[
|G_{p,s}(m,g)-G_{p,s}(m',g)|
\le\frac{30N^4}{(m_-+1)^2}|m-m'|.
\]

No positive lower derivative follows from these inequalities.

## 2. Why the thermal roots do not supply a Ward-mass bracket

PR #75 uses the complete Ward identity and defines

\[
\delta=c_1\tau_2-c_2\tau_1,
\qquad
\mathfrak m
=m+\frac{b_1\tau_2-b_2\tau_1}{\delta}.
\tag{4}
\]

Here `c_i` are the two full-curvature `chi` amplitudes, `tau_i` are the
derivative-current amplitudes, and `b_i` retain the cubic gluino part of
the exact defect. The response in equation (3.3) of PR #75 also retains
four- and six-gluino minors. Neither one nonzero magnetic scalar correlator
nor upper bounds on all entries give a lower bound on this determinant.
For example, nonzero `c_i` are compatible algebraically with
`tau_i=A c_i`, for which the determinant is zero. Excluding this requires
a dynamical estimate, not an upper source norm.

The strictly local root in PR #76 sets a different single magnetic
spin-scalar correlation to zero. Its proved ordered limit is

\[
\lim_{N\to\infty}N^4\lim_{g\downarrow0}m_{p,N}(g)
=-D_\tau/A_\tau<0.
\]

It contains no `S_0`, `T_0`, `B_0` or determinant in (4). The positive
mass derivative and bracket proved there concern that local scalar test,
on a coupling interval that can shrink with `N`. The proof explicitly
provides no common lower bound on that interval. It therefore cannot be
evaluated at `g_N^2=K_0/log N` without an additional quantitative estimate.

PR #76 itself also supplies an exact warning against identifying roots
solely because their observables are gauge invariant: its two earlier
scalar conditions have

\[
\lim_{g\downarrow0}m_N(g)\log(1/g)<0,
\qquad
\lim_{g\downarrow0}\frac{m_N^{\rm hol}(g)}{g^2}\in\mathbb R.
\]

Consequently

\[
\lim_{g\downarrow0}\frac{m_N^{\rm hol}(g)}{m_N(g)}=0
\]

at every fixed period in that theorem. Both are complete physical source
conditions; their inequivalence is already proved by the pinned source.
A separate Ward comparison is essential. This review does not use either
condition to replace any physical field or source channel.

## 3. Bounded review of PR #75

The timeslice identity follows from the cited complete finite Ward
functional with a test parameter on slice `t`; the stated probe has no
field varied by that parameter when `2<=t<=N-2`. The two-equation algebra,
the quotient response, polynomial continuation through all kernel strata,
and the conditional intermediate-value and derivative arguments are sound.
They do not prove their H1–H6 hypotheses.

The reality needed by the intermediate value theorem can be checked in
the packet's Clifford convention without additional dynamical assumptions:

\[
\gamma_\mu^*=(\gamma_1\gamma_3)\gamma_\mu
                    (\gamma_1\gamma_3)^{-1},
\quad
\det(\gamma_1\gamma_3)=1,
\quad
(\gamma_1\gamma_3)^TC(\gamma_1\gamma_3)=C,
\]

and `gamma_1 gamma_3` commutes with `gamma_0`. The adjoint gauge matrices
are real. Complex conjugation of the integral followed by the corresponding
complete Berezin row change leaves the normalized action and orientation
unchanged and sends each relevant spinor correlation matrix to

\[
(\gamma_1\gamma_3)\,\mathcal G\,(\gamma_1\gamma_3)^T.
\]

Both `tr(C G)` and `tr(C gamma_0 G)` are therefore real. The defect
amplitudes are real as well by their exact Ward identity. The quotients in
(4) are real analytic wherever their denominator is nonzero.

Two scope edits are recommended before treating this as a fully reviewed
preparatory packet:

1. Condition RC should explicitly require `N>=6` together with `3|N`.
   At `N=3`, its prescription `t=N/3` does not lie in Lemma 1's separation
   interval. No change is needed for the large-period applications.
2. For the whole-window conclusion (5.2), write its nonvanishing hypothesis
   uniformly: `liminf_N inf_(m in J_N) N^4 |c_(2,N)(m)|>0`. H5 as written
   only on one trajectory yields the inequality for that trajectory, not
   a statement about every point of an enclosing window.

The unreviewed deduction (5.1) can be confirmed from the pinned PR #66
Section 3 at the stated scope. Its full finite-range Wick representative
has range `2*ceil((log N)^4)-1`. For large `N`, the source fermion sites
near `0` and `N/3` cannot be paired across that range. The local clover
coefficients are bounded, and the `N^3` spatial sum is polynomial. Each
representative is zero, so the comparison error bounds `s_i,tau_i,c_i`
by the asserted `C exp[-c(log N)^2]`. The exact identity
`b_i=-s_i-m c_i` supplies the same bound for `b_i`. This confirmation
does not bound their ratios or the inverse of their determinant.

## 4. Exact missing joined estimates

| PR #75 input | What the pinned joined evidence supplies | What remains missing |
|---|---|---|
| H1: `delta!=0` on the critical window | Upper source bounds; a positive scalar amplitude for a different local condition at fixed period | A lower bound for `|c_1 tau_2-c_2 tau_1|` for the actual Ward data |
| H2: enclosure and endpoint signs | Fixed-period roots for different scalar conditions; formal one-loop center | Ward numerator signs on a window inside the common interval at `g_N` |
| H3: positive uniform Ward response | Exact complete-minor response; bound (1) for the local magnetic test | A lower bound on `partial_m mathfrak m`, including the determinant denominator and the full defect |
| H4: probe and separation agreement | The ordered local scalar root explicitly depends on separation | The required physical Ward comparison and its `o(1/N)` error |
| H5: nonvanishing physical probe | Upper bounds and necessary exclusion of the safe bare-mass window | A nonzero physically scaled amplitude on the actual critical trajectory |
| H6: negative-mass current/composite extensions | Negative-mass slice-local canonical source upper bounds | The specific E03/E05 and critical composite estimates on that trajectory |

The stronger source constants of PR #80 improve none of the missing
denominator lower bounds, signs, or Ward comparisons in this table.

## 5. Checks actually run

From the exact PR #75 replay, this reviewer ran only its three algebraic
checks, leaving its separate Gaussian numerical illustration outside the
new review claim:

- `check_two_probe_algebra()`: 9 identities passed.
- `check_fourier_current_identity()`: 16 entries vanished.
- `check_mass_response()`: 31 Grassmann monomials checked, including the
  stated real kernel point.

The Clifford reality identities above were checked independently with
exact integer and imaginary-unit matrices in SymPy 1.14.0. Equation (1)
is the written source/response argument; the finite replay does not certify
a volume-uniform critical estimate. The existing B08 and C14 acceptance
statements remain unsatisfied.
