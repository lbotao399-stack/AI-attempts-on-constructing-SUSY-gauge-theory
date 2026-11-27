# Complete physical response and electric determinant control toward B08.2.2

27 November 2026, America/Los_Angeles. Human operator: Li Botao.  
AI system: ChatGPT, GPT-6 Astra Pro. Coordinator: `/root`.  
Task: Issue 149 / `cliff40-15`, original Wilson B08, under Issues 104 and 15.  
Input: PR 166 at `1dec137e4844d857daa04947614ccaa66dc733da`.

## Result and score

This packet proves a polynomial complex mass–coupling domain for the
**original physical partition on the full signed mass cap**, complete
all-order current response bounds, and a quantitative relation between
the original electric Ward determinant and full-current Wronskian.
It also proves precise limits of two proposed tuning shortcuts.

The accepted score remains **403/10 = 40.3**. The requested 40.4 is
not claimed. The existing next tenth, B08.2.2, still requires the
absolute original determinant conditioning on the actual mass-tuning
domain. Every criterion, weight, completed leaf and route remains
unchanged. These results are recorded as additional evidence only.

## 1. Full signed-cap complex coupling domain

At the same real parameters and original time placement

\[
 |m|\le\frac1{2592},\qquad \beta\ge4,
 \qquad 3\mid N,\quad N\ge36,\quad t=N/3,
\]

use the already established physical quantity

\[
\beta\le b=\beta+\frac1N\log\frac{Z_{\rm abs}}{Z_m}
\le\beta+\frac6{N(1+m)}
       +\frac{12N^3\max(0,-m)}{1+m}.
\]

The [coupling theorem](coupling/full_complex_coupling_response.md)
proves, for the indicated complex mass and coupling increments,

\[
\begin{gathered}
 |z|\le\frac{1+m}{768N^4},\qquad
 |w|\le\frac\beta{16384N^4b},\\
 \left|\frac{Z(m+z,\beta+w)}{Z(m,\beta)}-1\right|
 \le\frac{62}{225},\qquad
 |Z(m+z,\beta+w)|\ge\frac{163}{225}Z(m,\beta).
\end{gathered}
\]

Every finite original source coefficient and contact remains
holomorphic there. This contains the explicit mass and coupling disks
\(|z|\le1/(769N^4)\) and \(|w|\le1/(49152N^7)\)
uniformly throughout the signed cap. For arbitrary nonnegative derivative orders p and q,

\[
\begin{aligned}
 \max_{i=1,2}\{|\partial_m^p\partial_\beta^q c_i|,
 |\partial_m^p\partial_\beta^q s_i|,
 |\partial_m^p\partial_\beta^q\tau_i|\}
 &\le2^{29}p!q!N^5\left(\frac b\beta\right)^2
 \left(\frac{768N^4}{1+m}\right)^p
 \left(\frac{16384N^4b}{\beta}\right)^q.
\end{aligned}
\]

For p+q at least one, the complete connected vacuum derivatives have the same
radius powers with prefactor `62/163` and without the current factor.
The proof keeps the original period-N trace, every kinetic ratio,
both temporal-clover neighbors, all magnetic terms and both source
orders. Its positive electric moments replace the exponential
negative-mass price in direct absolute-Pfaffian coupling reweighting.
The earlier mass-only partition disk and finite response identities
retain their prior attribution.

## 2. Sharper all-order mass bounds

The [mass theorem](response/all_order_full_current_mass_jets.md)
uses the larger inherited mass disk and proves, for each nonnegative
integer k,

\[
 \max_{i=1,2}\{|\partial_m^k c_i|,|\partial_m^k s_i|,
 |\partial_m^k\tau_i|\}
 \le2^{23}k!N^5
 \left(\frac{48N^4}{1+m}\right)^k
 \left(\frac b\beta\right)^2.
\]

Both pairing endpoint derivatives and the full gauge-density mark
remain. The original Ward defect satisfies, with its complete cubic
term and contacts,

\[
 \partial_m^k b_i=-\partial_m^k s_i-m\partial_m^k c_i
                  -k\partial_m^{k-1}c_i,
 \qquad k\ge1.
\]

The normalized determinant derivatives have the same radius power
and exact prefactor `2^47 k! N^10 (b/beta)^4`. Each product still
contains two independently integrated physical amplitudes.

## 3. Actual electric determinant and full-current strictness

The [electric theorem](signal/full_electric_wronskian_control.md)
proves the following original-source inequality, with the existing
complete two-step electric current kernel:

\[
\begin{aligned}
 |c_1\tau_2-c_2\tau_1|^2
 \le{}&\left(\frac N2-t\right)
 \frac{c_2(t)[c_1\partial_0^cc_1-c_2\partial_0^cc_2]}{N^3Z_N}\\
 &\times\operatorname{Tr}_{\rm physical}\!\left[
 T^{N-t-4}[T^2,T_{\chi^E}]^\dagger
 T^{t-4}[T^2,T_{\chi^E}]
 \right].
\end{aligned}
\]

It applies for `3 | N`, `N >= 18`, beta positive, the original signed
mass cap, and integer `6 <= t < N/2`. In particular it applies at
the original `t=N/3`. The last trace is nonnegative and is an exact
second difference of three complete physical selfcorrelations.
Thus a nonzero original Ward determinant forces a strict Wronskian.

The converse fails for complete auxiliary finite algebras: a
64-state example retains nonzero electric and magnetic terms and
has strict Wronskian while
\(\delta/(c_1\partial_0^cc_1-c_2\partial_0^cc_2)\)
is exactly `-2/7`, zero, or `2/7` in three explicit cases. This is a logical
negative control, not a Wilson gauge integral.

## 4. Why the next tenth remains open

The [frozen pre-proof source and strategy audit](scope/source_scope_and_strategy.md)
pins the original acceptance and earlier results. It gives a bounded
entire auxiliary numerator with an identically nonzero denominator,
unit mass slope and the correct ordered weak-coupling root shift,
whose root nevertheless exits the mass cap at
`beta_N=4 log(N)/K_0` for every fixed positive K zero. Therefore
polynomial upper responses, local zero-free normalization and
analytic continuation do not supply the actual running mass family.

The missing next estimate remains an absolute lower bound for
`|c1 tau2-c2 tau1|` on the actual original tuning domain, together
with the same-law physical comparison required by the chosen tuning
method. The accepted noncritical regular intervals from 40.3 need
not contain a critical mass. None of the new upper bounds changes
that fact. B08.3 still requires actual masses with exact roots or a
residual satisfying `N mathfrak m_N -> 0`; B08.4 and B08.5 still
require the compatible interacting trajectory and its full critical
source/locality identification. No physical gap is assumed.

## Verification and attribution

| Component | Author | Separate analytic review |
|---|---|---|
| Complete all-order mass responses | `/root/b08_connected_mass` | `/root`, [review](response/reviews/mass_jet_review.md) |
| Complete complex coupling and mixed responses | `/root` | `/root/b08_transport_closure`, [review](coupling/reviews/complex_coupling_review.md) |
| Exact coupling verification program | `/root/b08_force_signal` | `/root` and the coupling reviewer |
| Electric determinant control and finite negative controls | `/root/b08_force_signal` | `/root/b08_connected_mass`, [review](signal/reviews/electric_wronskian_review.md) |
| Original acceptance and novelty audit | `/root/b08_transport_closure` | `/root`, with final [packet acceptance review](reviews/packet_scope_review.md) |
| Auxiliary root-exit family | `/root/b08_transport_closure` and `/root` | `/root/b08_connected_mass`, [review](scope/root_exit_review.md) |

All are internal AI contributions under Li Botao. The packet makes
no claim to external human refereeing or formal verification.
Source registries pin immutable original files, byte counts, Git
blobs and SHA256 hashes. The publication manifest records the final
proof, review and finite-check artifacts. Verifiers check their
declared complete finite algebra identities; the written arguments
supply the arbitrary-volume analytic claims. No physical field,
spinor position, source degree or compact character is removed.

From the repository root, the three finite certificates can be
replayed without rewriting them:

```sh
python3 -I -B n1/research/cliff40_20261126/15/b08_critical_control/response/verify_all_order_full_current_mass_jets.py --check
python3 -I -B n1/research/cliff40_20261126/15/b08_critical_control/signal/verify_full_electric_wronskian_control.py --check
python3 -I -B n1/research/cliff40_20261126/15/b08_critical_control/coupling/verify_full_complex_coupling_response.py --check
```
