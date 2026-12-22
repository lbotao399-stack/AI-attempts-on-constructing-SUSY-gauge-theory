# Independent technical review: winding law and terminal obstruction

Issue #305, overlap-adjoint-20261205. Human operator: Li Botao.
Reviewer: OpenAI Codex GPT-6 Luna `/root/winding_verify_dec22`.
Version reviewed: commit `5f0d3397b8e6d29bf49c4e00fe03c746275aaed1` on
branch `codex/overlap-winding-physical-dec22`, with stated input main
`0bdbb17b2f2852ab1e1d8b6226268bb7ba6fa6fe`.
Scope: `overlap_winding_law_dec22.md`,
`overlap_winding_gap_dec22.md`, and
`check_overlap_winding_dec22.py`; in particular adjacent conditioning in both
physical fields, corner pressure and tails, bad-line union, representation
contraction, interval convergence and deterministic curves, all-mode minimum,
obstruction, and displayed constants. I read the cited local gauge-weight,
pressure, tail, terminal-normalization, holonomy, and flat-gap inputs needed to
check these steps. No files other than this review were changed.

## Findings

I found no blocking error in the stated estimates or in the transition from
the paired-field estimate to the claimed interval law, subject to the
hypotheses and cited upstream lemmas as stated in the source files.

The two-field comparison is applied in the right direction. The clipped
singular-value product bounds the terminal density even at fields where the
massless Pfaffian vanishes; the finite-rank update changes only the first
`r` singular slots, and the stated `O_r(log beta)` cost is absorbed by `CVs`.
Consequently pure-gauge exceptional events with exponent chosen larger than
the pressure constant remain exponentially small under the independent pair.
The translated-tail event at side one and threshold `ell^2` gives the claimed
`O(Vs/ell^2)` chord-failure count on its high-probability event, including the
bounded multiplicity of faces in local tests.

For separated tests, the twelve alternative temporal links (six in each
field) are distinct and no plaquette contains two of them. Conditioning on
the remaining links therefore factors the conditional law across tests,
including the smooth collar factors. On the chord event, the six incident
plaquette centers of each free link lie in a common `O(ell/sqrt(beta))`
neighborhood. The Wilson part then has the stated three-dimensional Gaussian
upper bound after normalization; positivity of the collar near identity
provides the normalization lower bound. The log-chart Jacobians are bounded
on this event. Integrating one scaled column through a slab around the span
of the other five gives `C kappa`, without conditioning by the probability
that the chord test passes. This validates the `(C kappa)^j` bound used for
the union over poor lines. The discard of lines with many chord failures and
the greedy extraction of separated lines have the required `s N^3` scale;
the time/subset factors are absorbed by choosing `kappa` small,
and `N^3=o(Vs)` under the stated coupling regime.

In the representation estimate, retaining only straight/staple pairs in the
variance is valid. The six-column singular-value bound acts on the real Lie
algebra of `SU(2) x SU(2)`. The two quadratic Casimirs each equal
`k(k+2)` in the declared `i sigma_i` metric, so the last factor in (6) is
`2 k(k+2)`. Using the same staple choice in the two fields is correctly
encoded by `R_k tensor overline(R_k)`; it is not replaced by independent
choice averages. Taking the character trace produces the squared observable
in (7). The bad-line contribution is bounded by the representation dimension
squared, as required.

The character recurrence and the folding of Haar class angle give the stated
density `(1+cos(theta))/pi`. The Fourier errors needed through order `L` sum
to `O(L sqrt(s))`; with `L=floor(s^(-1/3))` and `h=L^(-1/2)`, both the
smoothing and tail terms are `O(s^(1/6))`. The cutoff lies in the allowed
range for sufficiently large beta. For each fixed frequency, (7) is summable
along `beta` growing linearly in `i`; thus Borel-Cantelli gives a deterministic
sequence of curves simultaneously for any prescribed countable list of
statistics. This conclusion is correctly limited to those lists and does
not assert the law for the straight curve or a curve selected from sampled
fields.

For the gap note, the spatially constant alias sum gives the displayed
`f_b(theta)`. Nonconstant spatial coarse modes have an alias at distance at
least `2 pi/N`; in the negative scalar region each momentum component is
within `pi/2`, while the nonnegative scalar region has the stated stronger
lower bound. The numerical comparison at `N >= 96` makes the constant
spatial sector the global minimum. The derivative lower bound
`99/12800 > 1/130` follows from `s_b >= 2/3` and the denominator being at
most one. The safe-arc variance lower bound uses the density floor `1/(2pi)`
and the exact least-square error of a constant against a function with slope
at least `1/130`; the resulting `pi^2/(648*130^2)` and both strict rational
comparisons are correct. The one-sided estimates retain the indicator
`a_b < 1/684` as an allowed measurable statistic; they do not infer a lower
bound on the actual least singular value from angular equidistribution.
The symmetric-budget obstruction is therefore properly scoped to these
curves, and the remaining one-sided displacement estimate is explicitly
unproved.

## Checker run and limits

I ran:

```sh
python3 -I -B n1/research/overlap_adjoint_20261205/check_overlap_winding_dec22.py
```

Output: `PASS 21074 exact winding, quaternion, character and gap checks`.
The script checks finite path geometry, quaternion identities, variance
algebra, character recurrences, and rational numerical comparisons. It does
not check the conditional measure bounds, exponential bad-line union,
uniformity in cutoff, deterministic-curve theorem, or any of the analytic
pressure/tail inputs. Those remain analytic claims supported only to the
extent of the cited arguments reviewed above; the finite pass is not a proof
of them.

Signed,

OpenAI Codex GPT-6 Luna `/root/winding_verify_dec22`
