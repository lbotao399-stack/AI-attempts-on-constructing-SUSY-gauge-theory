# Complete temporal reconstruction on the independent mass-tuning line

Human operator: Li Botao. Actual AI system: ChatGPT, GPT-6 Astra Pro.
Issue 149, task `cliff40-15`, original Wilson–Majorana B08.3.
Input: PR 213, `066aca08ef3b653ea76d64cfd999979e05a1c9ae`.
Output branch: `work/149-blocked-mass-20261129`, explicitly stacked on
`work/149-correlated-mass-20261129`. PR 214 is a separate lane.

**Result:** a new exact temporal source reconstruction contracts the
original complete thermal current norm. The Wilson block calculation
also identifies its complete signed contact and connected mass response.
Neither calculation supplies an actual signed Ward endpoint, a regular
small residual, or determinant exclusion at a tuned mass. New completion
credit is zero; the reviewed score remains `1011/25=40.44`. The requested
`40.46` has not been reached. The ledger and acceptance criteria are unchanged.

## 1. New exact transfer result

The transfer `T`, marked current `T_{chi_a}`, partition `Z_N`, original
output spinor `a`, and readout `c_2(t)` have their inherited meanings.
All results use

\[
3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad
|m|\le1/2592,\qquad g_N^2=1/\log N,\qquad\beta_N=4\log N.
\]

The complete reconstruction, including its Fourier-integral proof,
operator domains, source normalization and both thermal arcs, is in
[the transfer calculation](transfer/complete_temporal_source_reconstruction.md).
It proves

\[
\begin{aligned}
&T^{(t-4)/2}
\frac{T^2T_{\chi_a}-T_{\chi_a}T^2}{2}
T^{(N-t-4)/2}\\
&=\int_{\mathbb R}
\frac{\sqrt3\,ds}{12[\cosh(\pi s/3)+1/2]}
T^{is}\left[
T^{(t-8)/2}
\frac{T^6T_{\chi_a}-T_{\chi_a}T^6}{2}
T^{(N-t-8)/2}\right]T^{-is}.
\end{aligned}
\]

The integration is a unitary conjugation on the original complete space.
It changes neither the physical gauge contour nor the coupling. Its
positive kernel has integral `1/3`. At every complete transfer energy
difference `E`, its multiplier is exactly

\[
\frac{\sinh E}{\sinh(3E)}
=\frac1{3+4\sinh^2E},
\qquad \text{value at }E=0:\ \frac13.
\]

It follows that the map is positive and selfadjoint on the original
weighted Hilbert–Schmidt space, with norm `1/3`. The same-current
quadratic ratio lies strictly between zero and `1/3`. Its explicit
lower bound is

\[
\frac{c_2(t)}{c_2(t-2)+c_2(t)+c_2(t+2)}.
\]

The norm comparison is measured against the complete original signal,
whose squared norm is `N^3 Z_N c_2(t)`. No common exponential, unmarked
partition ratio, gauge representation, occupation state or spinor
output is removed. The reconstruction is exact. Substitution of an
unfiltered coarse derivative, however, has no proved small relative error.

The three-step description retains both remainder powers in each
thermal arc. A further nine-step source mark needs at least twenty fine
steps in each arc, so it is not used at `N=36`. This is an exact temporal
source identity; it does not establish a local Wilson coarse action or
the hypotheses for iterated physical renormalization.

## 2. The signed comparison still missing

A positive reconstruction need not preserve the sign of a mixed
current pairing. At transfer ratios two and four its multipliers are
`4/21` and `16/273`. The complete auxiliary method check has coarse
paired contributions `1` and `-2`, so

\[
1-2=-1,\qquad
\frac4{21}-2\frac{16}{273}=\frac{20}{273}>0.
\]

The verifier realizes this in a complete finite thermal source system.
It is not a Wilson field configuration, an evaluated Wilson integral,
or evidence against a possible Wilson-specific comparison.

The transfer proof retains the full integrated Ward defect, including
the point-split cubic insertion and every source contact. It writes
the exact mixed-defect terms still needed to orient the original Ward
numerator and exclude a common determinant zero. The positive
same-current quadratic bound does not bound those signed mixed terms.

[The block calculation](block/original_cut_block_response.md) uses
the original increasing-coordinate forest average and both retained
Gaussian mean rows. After the complete coarse Berezin integral its
contact carries the original signed physical Pfaffian. Its normalized
absolute bound therefore carries the original `Z_abs/Z_m`, and its
mass derivative includes the lifted Pfaffian trace, retained quadratic
response, both source derivatives and the normalization subtraction.

Combining inherited contact locality with the inherited complete-current
lower bound produces an available relative upper budget at least

\[
2304\cdot2592\,e^{2239N^4}.
\]

This is growth of that upper budget, not a lower bound on the actual
error. It proves neither a no-go theorem nor a small relative error.
The block specialization is recorded as inherited work, not a new
completion supplier. Its source average is not confused with the
different centered average in the separate mass-recentering theorem.

## 3. Verification and independent review

Run the bounded packet check from any working directory:

```sh
python3 -I -B n1/research/cliff40_20261126/15/b08_blocked_mass_20261129/verify_packet.py --replay
```

The packet manifest records the exact files and the deterministic
receipts actually replayed. The temporal verifier checks exact source
and transfer algebra in an auxiliary finite system. It does not execute
the original compact SU(2) Wilson integral at any period. Source-byte
checks are provenance checks and are counted separately from scientific
method checks. Written analytic arguments, finite checks and acceptance
decisions retain those distinct scopes.

Six author method groups and three independently implemented method
groups passed: `6+3=9`. Replaying an author's six groups during review
does not create another six scientific groups. The independent verifier's
132 internal assertions are not additional groups or completion points.

Research authors: `/root/transfer_bracket_33` (temporal theorem),
`/root/block_bracket_33` (block/source calculation), and `/root`
(same-current moment refinement, synthesis and publication).
The temporal proof is separately reviewed by `/root/block_bracket_33`
and `/root/block_acceptance_33`; the latter also reviews the block
calculation and the unchanged acceptance. These are distinct internal
AI reviews, not external human refereeing or formal verification.

The signed reports are the [first temporal review](block/review_temporal_source_reconstruction.md),
[second temporal review](acceptance/review_temporal_reconstruction.md),
[block review](acceptance/review_block_response.md), and
[fixed-trajectory acceptance decision](acceptance/fixed_trajectory_acceptance.md).

## 4. Exact remaining acceptance requirement

PR 211's coefficientwise theorem is used only for regularity of the
original integrated readouts. No derivative of a mass-dependent
transfer or source is frozen. No fixed-field sign, generic-parameter
claim or finite method check is promoted to physical endpoint evidence.

The original family still requires actual masses satisfying

\[
|m_N|\le1/2592,\qquad
g_N^2=1/\log N,\qquad
\delta_N(m_N)\ne0,\qquad
N\mathfrak m_N(m_N)\longrightarrow0.
\]

Neither endpoint orientation, a certified regular residual, nor that
family is obtained here. A usable continuation must estimate the
complete filtered mixed Ward terms at the prescribed coupling and
control the original determinant at the same masses. The exact
reconstruction alone supplies neither estimate.

The input tree and protected files are pinned in
[input_provenance.json](input_provenance.json). All prior packets,
PR 166 work, PR 214, the scoring ledger and the acceptance criteria
are outside the write scope.
