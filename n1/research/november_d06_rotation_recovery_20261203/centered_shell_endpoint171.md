# R171: endpoint shell cost is centered and source weighted

D06 Issue #300 / PR #303, original Wilson–Majorana; parent
abbd3db4a9f845e80dd41d786eb95eb55d5513ac. This supplements
[sharp positive links](sharp_positive_link171.md). No sharp
operator derivative through a spectral crossing is assumed.

For the compact log-jitter family μ^J_t from that note,
the lower endpoint t→−∞ is exactly the original absolute
Pfaffian law by dominated convergence on the compact gauge
space, also on zero pairs (the smooth multiplier there is
e^t). Its logweight derivative is the nonnegative smooth
count ∑_i Pr(J>log s_i−t), taking probability one at s_i=0
and using a smooth even jitter density. Integrate the
centered covariance identity along this path if a smooth
regulator is desired. There is no sharp/smooth comparison
at intermediate t. One positive endpoint comparison to
the sharp floor is enough.

At t=T fixed, define ν_λ=e^(λΔ) μ_sharp / E_sharp e^(λΔ),
0≤λ≤1, with its own exact conditional-free normalization.
Here Δ is the exact
nonnegative tent sum of [the link note](sharp_positive_link171.md).
For fixed bounded B,
\[
 \mathbb E_{\rm smooth}B-\mathbb E_{\rm sharp}B
 =\int_0^1\operatorname{Cov}_{\nu_\lambda}(B,\Delta)\,d\lambda .
\]
The modulus is at most (E|J|/2) times
\(\int_0^1\mathbb E_{\nu_\lambda}[
 |B-\mathbb E_{\nu_\lambda}B|\, n_{\rm shell}]\,d\lambda\).
For a fixed pair covariance instead use κ3:
absolute bound (E|J|/2) times
\(\int_0^1 E_{\nu_\lambda}[
 |(F-EF)(G-EG)-C_{\nu_\lambda}(F,G)|
 n_{\rm shell}]\,d\lambda\).
This route has no artificial factor exp(δ n_shell) in
that invoice, but requires the centered law on the entire
short endpoint interpolation. A bound using only the sharp
law can require exponential shell moments. Fixed zero-sum
angular weights reduce to the B version under the
translation assumptions in the rational seam note.

A vanishing density n_shell/(6V) is not enough to pay
this bound in general. In a two-atom positive comparison,
make the sharp weights exactly 1/2 each (choose the underlying
weights accordingly). At atom A put r paired singulars
exactly at e^T; at B put all singular pairs outside the shell,
and outside the shell put all other pairs at either atom.
Then Δ_A=r E|J|/2, Δ_B=0. For B=1_A the difference is
(1/2)tanh(r E|J|/4). Choose E|J|=cδ for a fixed nonzero
symmetric jitter profile rescaled by δ→0, r=floor(1/δ),
and number of pairs much larger than r. The count fraction
vanishes and this centered endpoint error stays order one.
This is a finite-weight countermodel to a density-only
inference, NOT an annealed Wilson or D06 counterexample.

Related route check: main 46e4833947d6dbacaab3a176084274671ddeb27a
merged PR #449's strong absolute signed criterion and exact pairing
matchings (joint65_20261211/physical_1212/signed_radius.md,
wilson_band.md and matching.md). Their all-degree clipping
margin is proved only on the stated two signed mass bands and
tilings, not an interacting tuned supplier. The overlap
pressure obstruction there is distinct, not an input to
this Wilson calculation and not our research credit.
