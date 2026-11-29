# Retained-transfer score and Haar moments on the complete current

29 November 2026 UTC. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root/moment_control`.
Task `cliff40-15`, Issue 149, PR 166. Scientific input:
`b9166c73bd3c4f1504f9ae9967b56086e67c199f`.

The new exact local density envelope in
`weighted_local_transport.md`, equation (11), and the distinct
all-representation centered-score proof by `/root/weighted_source`
give squared score and full second/fourth angular bounds
with a retained transfer half-power. The normalization in every
result is the original current norm times `||T||_kin`.

Use exactly the original kinetic presentation and signed cap,

\[
T=K^{1/2}vF_m^{\rm can}K^{1/2},\qquad
|m|\le\frac1{2592},\qquad \beta\ge4.
\tag{1}
\]

## 1. Positive local envelope and the complete kinetic spectrum

For any original spatial bond, the preceding exact theorem gives

\[
\frac{T}{\|T\|_{\rm kin}}
\le6^{3/2}e^{6\pi/(1+m)}\frac{K_e}{\lambda_0}.
\tag{2}
\]

The identity on every other link and the complete canonical Fock
space is implicit in the original one-bond operator. The full
left and right Haar generators have the original normalization
`-i sigma_j/2`. On every original representation label n their
summed nonnegative squared angular momentum is

\[
-\sum_{j=1}^3(L_e^j)^2
=-\sum_{j=1}^3(R_e^j)^2,
\qquad
\text{eigenvalue }\frac{n(n+2)}4.
\tag{3}
\]

Both sides in (3) are the same complete one-link Casimir. The
inherited all-label Bessel bound and the newly reviewed score
bound are

\[
\log\frac{\lambda_0}{\lambda_n}
\ge\frac{n(n+1)}{2(\beta+n)},
\qquad
0\le\partial_\beta\log\frac{\lambda_n}{\lambda_0}
\le\frac{\log(\lambda_0/\lambda_n)}{\beta\log2}.
\tag{4}
\]

The first is [1, equation (10)]. The second is the new proof
`../source/sharper_centered_score_form.md`, equation (13), reviewed
in `review_centered_score.md`. Every representation, magnetic
label and coupling branch remains present.

## 2. Exact scalar maxima for the required weighted moments

For `1<=n<=beta`, (3)--(4) imply

\[
\frac{n(n+2)}4
\le\frac38n(n+1)
\le\frac{3\beta}2\log\frac{\lambda_0}{\lambda_n}.
\tag{5}
\]

For `n>=beta`, they imply instead

\[
\log\frac{\lambda_0}{\lambda_n}\ge\frac{n+1}4,
\qquad
\frac{n(n+2)}4\le\frac{(n+1)^2}4
\le4\left(\log\frac{\lambda_0}{\lambda_n}\right)^2.
\tag{6}
\]

At `n=0`, the angular and score eigenvalues are exactly zero.
For a nonnegative scalar x the exact maxima used below are

\[
\sup_{x\ge0}xe^{-x}=\frac1e,
\quad
\sup_{x\ge0}x^2e^{-x}=\frac4{e^2},
\quad
\sup_{x\ge0}x^3e^{-x}=\frac{27}{e^3},
\quad
\sup_{x\ge0}x^4e^{-x}=\frac{256}{e^4}.
\tag{7}
\]

Differentiation proves each maximum. Equations (4)--(7) give,
over the entire original representation sequence,

\[
\sup_{n\ge0}\frac{\lambda_n}{\lambda_0}
\left(\partial_\beta\log\frac{\lambda_n}{\lambda_0}\right)^2
\le\frac4{e^2\beta^2(\log2)^2},
\tag{8}
\]

\[
\begin{aligned}
\sup_{n\ge0}\frac{\lambda_n}{\lambda_0}\frac{n(n+2)}4
&\le\max\left(\frac{3\beta}{2e},\frac{16}{e^2}\right)
=\frac{3\beta}{2e},\\
\sup_{n\ge0}\frac{\lambda_n}{\lambda_0}
\left(\frac{n(n+2)}4\right)^2
&\le\max\left(\frac{9\beta^2}{e^2},\frac{4096}{e^4}\right)
\le\frac{256\beta^2}{e^4}.
\end{aligned}
\tag{9}
\]

The first final comparison uses `beta>=4` and `e>8/3`.
The second uses `beta^2>=16` and `e<3`.
All beta powers in (8)--(9) are exact bounds, not asymptotic
expansions or estimates on a finite representation interval.

## 3. Full weighted operator forms

Take the congruence of (2) by the commuting complete kinetic
score or Haar generators. Only the right side is diagonalized;
T need not commute with any Haar generator. Equations (8)--(9)
give, for any complete smooth gauge/Fock input f,

\[
\boxed{
\left\|T^{1/2}
\left[\partial_\beta^{(e)}\log K
-(\partial_\beta\log\lambda_0)I\right]f\right\|^2
\le
\frac{4\,6^{3/2}e^{6\pi/(1+m)}}
{e^2\beta^2(\log2)^2}\,
\|T\|_{\rm kin}\|f\|^2.
}
\tag{10}
\]

For the entire three-direction Haar column,

\[
\boxed{
\sum_{j=1}^3\|T^{1/2}L_e^jf\|^2
\le\frac{3\beta\,6^{3/2}e^{6\pi/(1+m)}}{2e}\,
\|T\|_{\rm kin}\|f\|^2,
}
\tag{11}
\]

\[
\boxed{
\left\|T^{1/2}
\left[-\sum_{j=1}^3(L_e^j)^2\right]f\right\|^2
\le\frac{256\beta^2\,6^{3/2}e^{6\pi/(1+m)}}{e^4}\,
\|T\|_{\rm kin}\|f\|^2.
}
\tag{12}
\]

Equations (11)--(12) hold with the full right generators in place
of the left generators, with the same constants. Adding both
original orientations adds their two positive bounds. All these
weighted compositions extend boundedly from the full smooth core;
the forms in (10)--(12) define their closures on every complete
input. No Haar derivative is removed from its original order.

## 4. The unchanged actual complete-current column

The original positive norm is

\[
\sum_a\left\|
T^{(t-4)/2}(TT_{\chi_a}T)T^{(N-t-4)/2}
\right\|_2^2=N^3Z_Nc_2(t)>0,
\qquad t=N/3,\quad3\mid N,\quad N\ge36.
\tag{13}
\]

Apply (10) to this exact full column, retain every spinor output,
and sum its complete physical input norm. The result is

\[
\boxed{\begin{aligned}
&\frac{\displaystyle\sum_a\left\|T^{1/2}
\left[\partial_\beta^{(e)}\log K
-(\partial_\beta\log\lambda_0)I\right]
T^{(t-4)/2}(TT_{\chi_a}T)T^{(N-t-4)/2}
\right\|_2^2}
{\|T\|_{\rm kin}N^3Z_Nc_2(t)}\\
&\qquad\le
\frac{4\,6^{3/2}e^{6\pi/(1+m)}}
{e^2\beta^2(\log2)^2},
\end{aligned}}
\tag{14}
\]

At `beta=4 log N` its right side becomes exactly

\[
\frac{6^{3/2}e^{6\pi/(1+m)}}
{4e^2(\log2)^2(\log N)^2}.
\tag{15}
\]

It tends to zero uniformly on the original signed mass cap.
The same complete-column substitution applies to (11)--(12),
with their displayed beta factors unchanged.

## 5. Scope required for using these bounds

These are retained-transfer weighted moments. They do not bound
the bare squared score or the bare fourth angular moment in the
unchanged current state. Removing the `T^(1/2)` on the left
would require a new estimate. Replacing the denominator by a
T-weighted current norm would require a same-source thermal ratio.

The actual electric remainder places its one-gluino density,
incoming/outgoing derivatives, centered scores and adjacent
transfer factors in particular orders. A coefficient between a
score and a Haar derivative cannot be commuted away. These
estimates can be used after an exact placement or
an independently proved comparison, retaining all resulting
commutators. The full physical numerator signs and admissible
mass condition remain open. The separately tasked
`/root/ward_cancellation` records the combined score/Haar estimate,
using the split in (5)--(6) and the sharper score bound in (4),
together with its independent exact radial-kernel calculation.

## Evidence

1. `n1/research/cliff40_20261126/15/b08_complete_current_energy_20261128/current/local_haar_current_transport.md`, equations (2), (6),
   (10), (15): original normalization, complete Bessel lower
   bound, and original current norm.
2. `weighted_local_transport.md`, equations (3)--(11): the new
   exact one-link positive density envelope and its complete
   kinematic scope.
3. `../source/sharper_centered_score_form.md`, equations (2)--(14):
   the new centered-score bound by `/root/weighted_source`.
4. `review_centered_score.md`: distinct review of source 3,
   including its frozen SHA-256.

**Signed:** ChatGPT, GPT-6 Astra Pro, `/root/moment_control`.
