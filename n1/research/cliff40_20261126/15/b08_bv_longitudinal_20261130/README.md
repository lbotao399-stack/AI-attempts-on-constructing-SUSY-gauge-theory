# Complete signed longitudinal covariance at the original current scale

30 November 2026. Human operator: Li Botao.
Actual AI system: ChatGPT, GPT-6 Astra Pro.
Independent BV/QME continuation of PR239 from
af8a1738822ea8644907c49dd702af12c2b6bfbd,
tree 79076ace0d981f7d9a7781f6158e2f14146f4d9a.

**Result:** the complete original numerator admits an exact physical
parity-resolved covariance and an exact joint center divided-difference
pairing. Both retain their signed electric–magnetic source factors.
Neither has a certified sign or a relative bound at the actual current
signal. No same-mass endpoint bracket, determinant margin, or original
admissible small-ratio sequence is proved. Reviewed score remains
**1011/25 = 40.44**; the target **809/20 = 40.45** is not established.

## 1. Antisymmetrize the complete rows before estimating

Keep the original family

\[
3\mid N,\quad N\ge36,\quad t=N/3,\quad
|m|\le1/2592,\quad\beta_N=4\log N.
\]

The [complete spectral calculation](spectral/complete_longitudinal_spectral_covariance.md)
first expands and exchanges both independent response histories in

\[
\frac{P}{Z_N^2}
=(\partial_0^cc_1)\tau_1-(\partial_0^cc_2)\tau_2.
\]

Its equation (4) is a full spinor contraction with no division by any
transition norm. It keeps the actual \(c_2\), including every
equal-eigenvalue contribution, and the regular derivative weights
\(\sinh E_{rs}\) and \(\sinh E_{rs}\tanh(tE_{rs}/2)\).
Here \(E_{rs}=\log(\lambda_r/\lambda_s)>0\) is the original physical
transfer gap; both thermal arcs are retained exactly.

The [physical parity theorem](parity/complete_physical_parity_resolution.md)
implements the inherited spatial inversion with
\(\Gamma(i\,\text{spatial inversion})\) on all canonical modes and
the reflected gauge pullback. It proves covariance of the complete
density, every ordered source monomial and the original transfer.
Its square is fermion parity. It preserves the full physical Gauss
space, temporal holonomy integration and both temporal seams.

A complete unitary change of basis on every momentum orbit
\(\{p,-p\}\) makes the original current and electric transition
spinors have the same gamma-zero eigenvalue. Every orbit, state,
phase and spinor output remains. The old within-transition gamma-zero
covariance becomes the covariance between the retained phase classes;
it is not discarded. Both original mixed physical readouts remain.

In this full basis, let covariance mean the weighted mixed sum minus
the product of the weighted sums, using the exact positive weights

\[
\frac{2(\lambda_r\lambda_s)^{(N-4)/2}
\sinh E_{rs}\sinh(tE_{rs}/2)
\|\langle r|T_\chi|s\rangle\|^2}
{N^3Z_NG_+},\qquad G_+=-\partial_0^cc_2>0.
\]

These weights sum to one over all positive-gap transitions. They
express a signed mean; the physical divisor remains the original
\(c_2\). The exact numerator is

\[
\boxed{\begin{aligned}
\frac{P}{(Z_Nc_2)^2}
={}&\left(\frac{G_+}{c_2}\right)^2
\operatorname{Cov}\!\left(
\coth(tE_{rs}/2)
\frac{\langle r|T_\chi|s\rangle^\dagger\gamma_0
                 \langle r|T_\chi|s\rangle}
     {\|\langle r|T_\chi|s\rangle\|^2},\right.\\
&\hspace{112pt}\left.
\frac{\operatorname{Re}[\langle r|T_\chi|s\rangle^\dagger
                 \langle r|T_{\chi^E}|s\rangle]}
     {\|\langle r|T_\chi|s\rangle\|^2}\right).
\end{aligned}}
\]

The nondivided formula remains the definition at zero current matrix
elements. The weighted means and mixed means are integrable by the
original neighboring-time full-source trace estimates; no lower gap
or separate uniform second-moment estimate is assumed.

The thermal factor of the complete two-history determinant is
\(\sinh[t(E_{r_1s_1}-E_{r_2s_2})/2]\), with its gamma-zero sign,
for equal phase signs. Opposite signs instead retain
\(\sinh[t(E_{r_1s_1}+E_{r_2s_2})/2]\), again with its sign.
The spectral proof displays all four channels. A positive scalar
divided difference does not sign their complete electric/current
source determinant.

## 2. Determinant and retained history mismatch

With the inherited full derivative electric norm \(A\), signed
electric–magnetic cross \(C\), strict Wronskian
\(W=c_1\partial_0^cc_1-c_2\partial_0^cc_2\), and
\(\widehat\delta=Z_N^2\delta\), the same calculation gives

\[
\boxed{\delta=\frac{W(A+C)}{G_+}
                  +\frac{c_1P}{Z_N^2G_+},\qquad
P=0\ \Longrightarrow\
\frac{\widehat\delta}{(Z_Nc_2)^2}
=\frac{W}{c_2^2}\frac{A+C}{G_+}.}
\]

The complete mean of the electric interference fraction is exactly
\((A+C)/G_+\). A signed covariance supplies the numerator sign;
a nonzero mean supplies determinant exclusion at a numerator zero.
Neither is established by positivity of the electric norm alone.

The exact history-exchange residual from the inherited polynomial
trial becomes the different signed pairing

\[
\left(\frac{G_+}{c_2}\right)^2
\operatorname{Cov}\!\left(
\coth(tE_{rs}/2)
\frac{\langle r|T_\chi|s\rangle^\dagger\gamma_0
                 \langle r|T_\chi|s\rangle}
     {\|\langle r|T_\chi|s\rangle\|^2},\
e^{-80N^3}(\lambda_r-\lambda_s)^2\right).
\]

Its full antisymmetrized sum retains
\((\lambda_{r_2}-\lambda_{s_2})^2
-(\lambda_{r_1}-\lambda_{s_1})^2\) with the actual gamma-zero
weight. The original \(P=0\) relation does not cancel it. This is
an exact signed pairing at the physical signal scale, not an
absolute polynomial norm bound.

## 3. Joint center-character resolution

The [complete Haar calculation](haar/complete_joint_center_longitudinal_pairing.md)
retains the full original Berezin polynomials in both histories.
It flips all spatial links on slices \(t-1,t+1\), reversing exactly
the four complete temporal slabs beginning at \(t-2,t-1,t,t+1\).
The electric derivative rows are odd, their magnetic partners even,
and the entire probe at zero is unchanged.

After independent center averaging and history antisymmetrization,
the source-symmetric sum term and source-antisymmetric difference
term are equal by a change of the first entire history. Their sum
therefore gives equation (5) of that proof: coefficient \(1/2\), the
full Wilson exponential, the sinh of the difference of the two
complete slab sums, and all four antisymmetric original source
products. The scalar divided difference has the exact continuous
value one at zero and is at least one elsewhere. Its remaining
source pairing is signed and unevaluated.

The full finite-character counterpart has coefficient \(1/4\) and
both cross-history products with their opposite signs. The original
cutoff is unchanged. If an error is squared, all three terms
\(w^2-2ww_J+w_J^2\) and their complete source contractions remain.
There is no weighted cancellation inferred from an unweighted Haar
identity. A transfer gap square is not a fixed-link slab function:
its auxiliary ordered history has two extra original transfers,
with the same \(\beta_N,m,Z_N\).

## 4. Acceptance, exact checks and preservation

The [signed endpoint record](signed/complete_longitudinal_endpoint_scope.md)
and [acceptance review](acceptance/acceptance_review.md) retain the
original alternative

\[
\frac{P}{\widehat\delta}
=\frac{mW+(\partial_0^cc_1)b_1-(\partial_0^cc_2)b_2}
       {W+c_1b_2-c_2b_1},\qquad
N\left|\frac{P}{\widehat\delta}\right|\longrightarrow0
\]

on the original regular set. No sequence or endpoint signs are
constructed. The full scalar Ward contact still cancels the apparent
bare-mass Wronskian slope. No fixed cap endpoint, gap, uniqueness,
positive cross or new admissibility condition is imposed.

Three joined exact method groups cover the physical parity
implementation, complete spectral antisymmetrization and joint
center pairing. The signed scope record and all review checks add
zero groups and zero completion credit. Finite algebra checks do
not evaluate the physical interacting source integral. Distinct
internal AI reviews, contributor disclosures and complete source
pins are recorded in [reviews](reviews/),
[input provenance](input_provenance.json) and the frozen
[manifest](verification_manifest.json). No external human review
or proof-assistant certification is claimed.

From the repository root, with Python 3.12, SymPy 1.14.0 and
mpmath 1.3.0:

```sh
python -I -B n1/research/cliff40_20261126/15/b08_bv_longitudinal_20261130/verify_packet.py --replay
python -I -B docs/maintenance/research_index.py --check
```

The dedicated workflow runs these checks at the published head.
The inherited variational workflow separately checks current source
bytes and replays its immutable af8a1738 gate in an exact worktree;
its generated-index snapshot belongs to that historical revision.
All earlier scientific files, Pfaffian sources, contacts, verifier
receipts and manifests remain unchanged. The global research index
is regenerated with the unchanged generator. Direct Ward PR227,
the canonical ledger and all original acceptance criteria remain.
