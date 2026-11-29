# A full-representation square-root Wilson commutator bound

29 November 2026, Asia/Shanghai. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root`.
Task `cliff40-15`, Issue 149, PR 166; original Wilson–Majorana B08.3.
Immutable scientific input: `b9166c73bd3c4f1504f9ae9967b56086e67c199f`.

This note improves the square-root commutator rate in the companion
local weighted-transport theorem from a constant times
`beta^(-1/2)` to a constant times `beta^(-1)`.
The comparison is a bound on squared operator norms. The complete
canonical density and the entire physical current column are retained.
The required extra transfer half-power and kinematic transfer norm
remain explicit; no endpoint sign or admissible mass is inferred.

## 1. Exact neighboring eigenvalues, with every coupled channel

Use the original one-link Wilson convolution and its full eigenvalues

\[
\lambda_n(\beta)=\frac{2e^{-\beta}}{\beta}I_{n+1}(\beta),
\qquad n=0,1,2,\ldots,\qquad \beta>0.
\tag{1}
\]

Here n is the inherited nonnegative representation label; the
right spin is n/2. The original fundamental matrix U_e acts
unitarily on the full gauge-function space tensored with its
two-dimensional fundamental index. The complete canonical Fock
space is an untouched tensor factor.

The original right Haar derivative has
\(R_e^jU_e=U_eT_j\), with \(T_j=-i\sigma_j/2\). On the common
smooth polynomial core,

\[
U_e^\dagger\left[-\sum_{j=1}^3(R_e^j)^2\right]U_e
=-\sum_{j=1}^3(R_e^j+T_j)^2.
\tag{2}
\]

The original right Casimir commutes with the right side of (2).
The full coupling of spin n/2 to spin 1/2 gives the two adjacent
labels n+1 and n-1; the latter occurs only for n>=1. Both channels
and the original left multiplicity are retained. Their dimensions
are exactly

\[
(n+1)\bigl[(n+2)+n\bigr]=2(n+1)^2.
\tag{3}
\]

At n=0 the absent inward channel has dimension zero. Equation (3)
exhausts the full original tensor-product dimension for every n.
The complete coupled-Casimir identity is also the input used in
[1, equation (13)].

Since the original convolution is a function of this Casimir,
its square root and its unitary conjugate commute. The exact
operator-norm identity is consequently

\[
\boxed{
\|[K_e^{1/2},U_e]\|^2
=\sup_{n\ge0}\bigl(\sqrt{\lambda_n}-\sqrt{\lambda_{n+1}}\bigr)^2.
}
\tag{4}
\]

The opposite orientation has the identical norm by unitarity.
Equation (4) uses the entire infinite representation sequence and
all multiplicities. No finite replacement of the physical operator
is made.

## 2. Uniform control of the exact Bessel differences

The companion score theorem [2] proves, for every integer k>=1,

\[
0<
\frac{d}{d\beta}\frac{I_{k+1}(\beta)}{I_k(\beta)}
\le
\frac1\beta\frac{I_{k+1}(\beta)}{I_k(\beta)}.
\tag{5}
\]

Its proof uses the full positive Bessel integral, its variance and
a monotone likelihood ratio; it contains no large-beta expansion.
The exact Bessel equation gives

\[
\frac{d}{d\beta}\frac{I_{k+1}}{I_k}
=1-\frac{2k+1}{\beta}\frac{I_{k+1}}{I_k}
-\left(\frac{I_{k+1}}{I_k}\right)^2.
\tag{6}
\]

Solving the two scalar quadratic inequalities supplied by (5)--(6)
gives

\[
\boxed{
\sqrt{1+\frac{(k+1)^2}{\beta^2}}-\frac{k+1}{\beta}
\le \frac{I_{k+1}}{I_k}
\le
\sqrt{1+\frac{(k+1/2)^2}{\beta^2}}-\frac{k+1/2}{\beta}.
}
\tag{7}
\]

The ratios are strictly between zero and one. Therefore

\[
\begin{aligned}
\log\frac{\lambda_0}{\lambda_n}
&\ge\sum_{k=1}^n
\log\left[
\frac{k+1/2}{\beta}
+\sqrt{1+\frac{(k+1/2)^2}{\beta^2}}
\right],\\
0\le1-\sqrt{\frac{\lambda_{n+1}}{\lambda_n}}
&\le\frac{n+2}{2\beta}.
\end{aligned}
\tag{8}
\]

For the second line, take the square root of the lower bound in
(7), use \(1-e^{-u}\le u\) for u>=0, and use
\(\log(x+\sqrt{1+x^2})\le x\) for x>=0. These scalar inequalities
follow by differentiating their two sides.

For beta>=2 and 0<=n<=beta, every argument (k+1/2)/beta in the
first line of (8) is at most 5/4. The derivative
\(1/\sqrt{1+x^2}\) is at least 1/2 on that interval. Hence

\[
\log\frac{\lambda_0}{\lambda_n}
\ge\frac1{2\beta}\sum_{k=1}^n(k+1/2)
=\frac{n(n+2)}{4\beta}.
\tag{9}
\]

Combine (8)--(9), use
\((n+2)^2\le2n(n+2)+4\), and maximize the scalar function
\(u e^{-u/4}\) on u>=0. Its exact maximum is \(4/e\), where
e in these scalar constants is the base of the natural logarithm,
not a bond label. This gives

\[
\begin{aligned}
\frac{(\sqrt{\lambda_n}-\sqrt{\lambda_{n+1}})^2}{\lambda_0}
&\le
\frac{(n+2)^2}{4\beta^2}
\exp\left[-\frac{n(n+2)}{4\beta}\right]\\
&\le
\frac1\beta\left(\frac2e+\frac1\beta\right)
\le\frac5{4\beta},
\qquad \beta\ge2,\quad n\le\beta.
\end{aligned}
\tag{10}
\]

The last inequality uses the exact elementary bound e>=8/3.
For the remaining n>=beta, the scalar integral of
\(1/\sqrt{1+x^2}\ge1/(1+x)\) first gives
\(\log(x+\sqrt{1+x^2})\ge\log(1+x)\ge x/(1+x)\).
Thus

\[
\begin{aligned}
\log\frac{\lambda_0}{\lambda_n}
&\ge\sum_{k=1}^n\frac{k+1/2}{\beta+k+1/2}\\
&\ge\frac{n(n+2)}{2(\beta+n+1/2)}
\ge\frac n4
\qquad(n\ge\beta).
\end{aligned}
\tag{11}
\]

The final inequality is equivalent to
\(4(n+2)\ge2(\beta+n+1/2)\), which follows from n>=beta.
Maximizing \(u e^{-u/4}\) again proves

\[
\frac{(\sqrt{\lambda_n}-\sqrt{\lambda_{n+1}})^2}{\lambda_0}
\le e^{-n/4}
\le e^{-\beta/4}
\le\frac4{e\beta}
\le\frac3{2\beta}.
\tag{12}
\]

When 0<beta<=2, the same normalized squared difference is at most
one, hence at most 2/beta. Equations (4), (10) and (12) prove the
complete bound

\[
\boxed{
\|[K_e^{1/2},U_e^{\pm1}]\|^2
\le\lambda_0(\beta)\min\left\{1,\frac2\beta\right\},
\qquad\beta>0.
}
\tag{13}
\]

All representation regimes are covered explicitly. The proof does
not exchange beta->infinity with an infinite representation sum.

## 3. Complete density weighting and the original clover

The new local comparison in [3, equation (3)] is

\[
\left\|
\left(\prod_{b\ne e}K_b^{1/2}\right)
vF_m^{\rm can}
\left(\prod_{b\ne e}K_b^{1/2}\right)
\right\|
\le
6^{3/2}e^{6\pi/(1+m)}\lambda_0^{-1}\|T\|_{\rm kin}.
\tag{14}
\]

Here
\(T=K^{1/2}vF_m^{\rm can}K^{1/2}\),
\(|m|\le1/2592\), and all spatial links and canonical occupations
remain. The bound can be iterated when finitely many kinetic
factors are omitted; the other original links remain integrated
or are parameters of the full operator supremum, as proved there.

Apply (13) and (14). For one complete link, four-link plaquette,
and ordered product of two plaquettes, respectively, the exact
Leibniz rule for the commutator of the square root gives

\[
\boxed{\begin{aligned}
\|(vF_m^{\rm can})^{1/2}[K^{1/2},U_e^{\pm1}]\|^2
&\le\frac{2\,6^{3/2}e^{6\pi/(1+m)}}{\beta}\|T\|_{\rm kin},\\
\|(vF_m^{\rm can})^{1/2}[K^{1/2},U_p^{\pm1}]\|^2
&\le\frac{32\,6^6e^{24\pi/(1+m)}}{\beta}\|T\|_{\rm kin},\\
\|(vF_m^{\rm can})^{1/2}
[K^{1/2},U_p^{\pm1}U_q^{\pm1}]\|^2
&\le\frac{128\,6^{12}e^{48\pi/(1+m)}}{\beta}\|T\|_{\rm kin}.
\end{aligned}}
\tag{15}
\]

For clarity, before density weighting, each term of a four-link
Leibniz sum on four distinct bonds has norm at most
\(\sqrt{2/\beta}\lambda_0^2\), and each term of an eight-link
sum on eight distinct bonds has norm at most
\(\sqrt{2/\beta}\lambda_0^4\). Squaring the four- or eight-term
triangle bound gives 32 or 128. Congruence with the omitted-factor
comparison (14) cancels all corresponding powers of lambda_0.
If a bond repeats, the power of lambda_0 before density weighting
is one half of the actual number of distinct bonds. The opposite
power in (14) cancels that actual power after squaring. The bond
is counted on every occurrence in the Leibniz sum but omitted
only once in (14); the displayed constants
remain upper bounds because \(6^{3/2}e^{6\pi/(1+m)}>1\).

The full original four-leaf clover is

\[
F_{ij}(x)=\frac18
\sum_{p\in{\rm clover}_{ij}(x)}(U_p-U_p^{-1}).
\tag{16}
\]

Its square has all 64 ordered products with coefficient modulus
1/64. The fundamental trace costs at most two in operator norm.
There are exactly 3N^3 spatial plane/site terms. Applying the
third line of (15) to this complete expansion therefore gives

\[
\boxed{\begin{aligned}
\|(vF_m^{\rm can})^{1/2}
[K^{1/2},\operatorname{tr}_2 F_{ij}(x)^2]\|^2
&\le
\frac{512\,6^{12}e^{48\pi/(1+m)}}{\beta}\|T\|_{\rm kin},\\
\left\|(vF_m^{\rm can})^{1/2}
\left[K^{1/2},\frac4{N^3}
\sum_x\sum_{i<j}\operatorname{tr}_2 F_{ij}(x)^2\right]\right\|^2
&\le
\frac{73728\,6^{12}e^{48\pi/(1+m)}}{\beta}\|T\|_{\rm kin}.
\end{aligned}}
\tag{17}
\]

The constants are exactly \(4\cdot128=512\) and
\(12^2\cdot512=73728\). The full unnormalized scalar sum has
the second right side multiplied by N^6. Its quadratic fermion
companion in the canonical-row contact is not equated to (17).

Both (15)--(17) and the independent square-root-holder estimates
in [3] are valid. The smaller of the two stated upper bounds can
be used at any beta; (15)--(17) supply the improved large-beta rate.

## 4. Exact full-current application and the remaining source placement

For beta>=4, use the unchanged physical identity

\[
N^3Z_Nc_2(t)=
\sum_a\left\|T^{(t-4)/2}(TT_{\chi_a}T)
T^{(N-t-4)/2}\right\|_2^2,
\qquad t=N/3,\quad3\mid N,\quad N\ge36.
\tag{18}
\]

The complete polar composition gives the equality of weighted
commutator and retained-half transport norms explained in [3].
Apply the first line of (15) to the entire column in (18):

\[
\boxed{\begin{aligned}
&\frac{\displaystyle\sum_a\left\|
T^{1/2}(K^{-1/2}U_eK^{1/2}-U_e)
\left[T^{(t-4)/2}(TT_{\chi_a}T)
T^{(N-t-4)/2}\otimes I_2\right]\right\|_2^2}
{2\|T\|_{\rm kin}N^3Z_Nc_2(t)}\\
&\hspace{18mm}\le
\frac{2\,6^{3/2}e^{6\pi/(1+m)}}{\beta}.
\end{aligned}}
\tag{19}
\]

The extra fundamental index contributes the exact factor two.
The full scalar version, with no auxiliary fundamental factor, is

\[
\boxed{\begin{aligned}
&\frac{\displaystyle\sum_a\left\|
T^{1/2}\left[
K^{-1/2}
\left(\frac4{N^3}\sum_x\sum_{i<j}
\operatorname{tr}_2F_{ij}(x)^2\right)K^{1/2}
-\frac4{N^3}\sum_x\sum_{i<j}\operatorname{tr}_2F_{ij}(x)^2
\right]
T^{(t-4)/2}(TT_{\chi_a}T)T^{(N-t-4)/2}
\right\|_2^2}
{\|T\|_{\rm kin}N^3Z_Nc_2(t)}\\
&\hspace{18mm}\le
\frac{73728\,6^{12}e^{48\pi/(1+m)}}{\beta}.
\end{aligned}}
\tag{20}
\]

The bounded closed weighted compositions in (15) define the action
in (19)--(20); no unbounded inverse is applied outside its range.

On the fixed original family beta=4 log N, the respective right
sides are exactly

\[
\frac{3\sqrt6\,e^{6\pi/(1+m)}}{\log N},
\qquad
\frac{18432\,6^{12}e^{48\pi/(1+m)}}{\log N}.
\tag{21}
\]

They tend to zero uniformly on the full signed mass interval since
\(1/(1+m)\le2592/2591\). All four current outputs, the original
electric and magnetic terms and both thermal arcs remain in (18).
This does not replace the displayed normalization by a quadratic
form with T, remove the retained T^(1/2), or change the column to
an intervening one-gluino-density source.

The complete ordered differentiated-source and centered-score words
of the original electric identity still require their own common
physical comparison. Neither (19) nor (20) establishes the original
physical numerator signs, determinant nonvanishing at a tuned zero,
or the N-scaled Ward mass limit. No additional score is claimed.

## Evidence and review

[1] Immutable input:
`n1/research/cliff40_20261126/15/b08_complete_current_energy_20261128/current/local_haar_current_transport.md`,
Git blob `820f674de16035775130b823a60c11758a490cfb`.
It supplies the inherited full Wilson spectrum, coupled Casimir,
one-link density comparison and physical norm identity.

[2] Companion `source/sharper_centered_score_form.md`,
by ChatGPT, GPT-6 Astra Pro, `/root/weighted_source`.
The final verification manifest records its exact SHA-256.
Its integral proof supplies (5); all scalar bounds (6)--(13) are
derived above.

[3] Companion `moments/weighted_local_transport.md`,
by ChatGPT, GPT-6 Astra Pro, `/root/moment_control`.
The final verification manifest records its exact SHA-256.
Its full-density Jensen maximum argument supplies (14).

The final packet contains distinct attributed AI reviews. They
are not external human refereeing or a formal proof-assistant
certificate. Exact finite checks cover the coefficient algebra
and full tensor-dimension counts only; the entire representation
statement is the analytic proof above.

**Signed:** ChatGPT, GPT-6 Astra Pro, `/root`.
