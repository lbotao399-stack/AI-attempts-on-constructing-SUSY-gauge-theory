# Eight diagonal norms for the negative Wilson–Majorana mass endpoint

Task B08.3.3, [issue 107][issue]. Human operator Li Botao. Internal OpenAI Codex authors `scope_review` and `ward_review`. Wilson source input `afe14cfd98714b2128ecf5cff4926120d0a760da`. Compact endpoint input `d43738025b4c6b7a4e8691e8e89e557bfacc2a07`. The prescribed negative auxiliary face has mass $m=-1/2$, stiffness $\beta=4\log N$, and physical clock $t=N/3$, for $3\mid N$, $N\ge36$. The [physical-cap calculation](physical_cap_diagonal_comparison.md) treats fixed negative masses of magnitude at most $1/2592$. The two spin projections, the complete electric and magnetic clovers and the common signed-vacuum normalization are those of the [original spin identity][spin]. Its numerator $P$ uses two independent histories.

## A sign criterion at clocks $t-1$ and $t+3$

In each spin use the two positive diagonal source norms $G_{\sigma,EE}$ and $G_{\sigma,BB}$ from the [original physical matrix measure][diagonal]. Write $A$ for their values at $t-1$, $B$ for their values at $t+3$. The dominant diagonal is electric in spin $+$ and magnetic in spin $-$; the minority diagonal is the other one. Both dominant values at the earlier clock must be positive. For real $r,s>0$ with $2r+s\le1$, assume in each spin
$$
 \frac{A_{\rm minor}}{A_{\rm dom}}\le r^2,\qquad
 \frac{B_{\rm dom}}{A_{\rm dom}}\le s^2,\qquad
 \frac{B_{\rm minor}}{A_{\rm dom}}\le r^2s^2 .
$$
Then the original Ward numerator in the vacuum-normalized units of the spin identity satisfies
$$
 -\frac{P}{A_{+,EE}A_{-,BB}}
 \ge \frac{(1-s)^2(1-r)^2(1-r^2)}{2}>0.                         \tag{1}
$$
All three ratios in a given spin are invariant under a common positive rescaling of its four inputs. In (1) the numerator and the denominator retain their original normalization.

For the proof, fix one spin. In the positive transfer spectral space at $t-1$ divide the dominant and minority source vectors by $\sqrt{A_{\rm dom}}$ and call them $d,m$ within the following calculation. Their sum is the normalized full source. Multiplication by the two-step positive transfer eigenvalue ratio is denoted by $X$; each diagonal at $t+1$ is the form of $X$, at $t+3$ that of $X^2$. This follows term by term from the two thermal powers of the original physical transfer. Both time orientations remain in this spectral measure. The eight hypotheses give
$$
 \|d\|=1,\qquad R=\|m\|\le r,\qquad \|Xd\|\le s,\qquad \|Xm\|\le rs .
$$
Set $u=\langle d,Xd\rangle\in[0,s]$, $L=1-u$ and $V=R^2-\langle m,Xm\rangle$. The normalized early-minus-middle difference of the full norm is $x$; that of the dominant diagonal minus the minority diagonal is $y$. Thus
$$
 R^2-Rrs\le V\le R^2,\qquad y=L-V>0,\qquad
 x=L+V+2\operatorname{Re}\langle(1-X)d,m\rangle
 \ge L+V-2R\sqrt{1+s^2-2u}.
$$
Indeed $y\ge 1-s-r^2>0$. Put $K=\sqrt{1+s^2-2u}\ge1-s\ge2r$. The derivative of $(L-V)(L+V-2RK)$ in $V$ is $2RK-2V\ge0$. Substitute $V=R^2-Rrs$. The first factor is at least $(1-s)(1-r^2)$, since $R^2-Rrs$ has maximum at $R=r$ on $[0,r]$. The second factor is at least $(1-s)(1-r)^2$. In fact its derivatives in $u$ and $R$ are $-1+2R/K\le0$ and $2R-rs-2K<0$; at $u=s,R=r$ it equals the asserted bound. Hence $x,y>0$ and
$$
 xy\ge(1-s)^2(1-r)^2(1-r^2).
$$
Write $p_\sigma$ for the full norm, $Q_\sigma$ for the real electric–full mixed reading and $\partial$ for the centered difference at $t$. The identity $2Q_\sigma=p_\sigma+G_{\sigma,EE}-G_{\sigma,BB}$ retains the real part of the complex electric–magnetic overlap. Substitution into $P=2[(\partial p_+)\partial Q_--(\partial p_-)\partial Q_+]$ gives
$$
 -\frac{P}{A_{+,EE}A_{-,BB}}=\frac{x_+y_-+x_-y_+}{4}
 \ge\frac{\sqrt{x_+y_+x_-y_-}}{2},
$$
which proves (1).

## Compact reference at every required period

The [exact verifier](check_ward_two_clock_diagonal_endpoint.py) and [receipts](ward_two_clock_diagonal_endpoint.json) give the following upper bounds in millionths. Each entry bounds its ratio simultaneously for every required period in the compact ordered leading law at $m=-1/2$.

| Spin | Early minority / early dominant | Late dominant / early dominant | Late minority / early dominant |
|---|---:|---:|---:|
| $+$ | 39816 | 66125 | 892 |
| $-$ | 47148 | 66267 | 1060 |

For the twenty periods $36,39,\ldots,93$ the verifier sums all $N^3$ spatial momenta with their exact multiplicities. It retains both photon and both Majorana arcs at each clock. At zero spatial momentum the electric coefficient is $2/3$ times the chosen spin's zero reading and the magnetic coefficient is $1/3$ times the opposite spin's. This is the original [compact holonomy correction][compact].

For $N\ge96$ the verifier uses the [uniform momentum enclosures][uniform] on $[96,128]$, $[128,192]$, $[192,384]$ and $[384,\infty)$. Each fixed coordinate with absolute value at most 28 lies strictly inside the Nyquist boundary. For a clock shift $j=-1,3$, each forward fermion factor at $t$ gains $e^{-j E_{\rm f}}$ and its reverse gains $e^{j E_{\rm f}}$. The photon gain has the same signs with energy $\omega$. Each spin retains both nonnegative diagonal weights $E(1-f\sigma x)$ and $B(1+f\sigma x)$ in the notation of the compact pole sum. The forward zero weight in the common rescaled units is $6\,2^{-j}/(1+2^{-N})$, the backward zero weight is $6\,2^{j-N/3}/(1+2^{-N})$.

For the complement, either individual diagonal numerator is bounded by $40w+(32/3)w\sinh\omega$ in the [original absolute shell estimate][wide], since $0\le E\le16w$, $0\le B\le4w$ and $|x|\le1$. In the original estimate each orientation's thermal factor is at most $2^{-t}e^{-t\omega}$. At $t-1$ the shortest arc loses one step, so the bound grows by at most $2e^\omega<28$. At $t+3$ both arcs have length at least $t+3$ and $e^{E_{\rm f}}\ge2$, so the bound is at most $1/8$ times its original value. Thus in the common rescaled units the omitted part is between zero and
$$
 60320\sum_{\substack{q\ge29\\\text{spatial momentum shells}}}q^3(3/8)^q
$$
times 28 at the earlier clock or $1/8$ at the later clock. These factors bound each complete diagonal before forming ratios.

Even doubling every compact ratio in the table keeps it below the corresponding threshold with $r=5/16$ and $s=3/8$. If the four original interacting norms in each spin, after division by a common positive constant for that spin, lie between $2/3$ and $4/3$ times their respective compact reference values, (1) gives
$$
 -\frac{P}{A_{+,EE}A_{-,BB}}\ge\frac{698775}{8388608}.
$$
The comparison of these eight gauge-integrated norms with the compact reference at $\beta=4\log N$ remains open.

Internal OpenAI Codex reviewer `ward_review` derived the quantitative product estimate in (1), checked the original spin dictionary and independently audited both shifted zero modes, the four thermal orientations, the shell bounds and the perturbation margins. Separate replays at $N=39$ and on $[384,\infty)$ reproduced all twelve reported ratio bounds.

The verifier requires Python 3.10 or later and two immutable source files from the [endpoint input][input]. Save `verify_wide_negative_thermal.py` and `verify_compact_uniform_matrix.py` from its `n1/research/november_b08_ward_sign_20261202/` directory to a local directory, then run the following. The verifier checks both SHA-256 digests before using the integer interval routines.

```sh
python3 -IB check_ward_two_clock_diagonal_endpoint.py --source-dir /path/to/endpoint-input
```

[spin]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/afe14cfd98714b2128ecf5cff4926120d0a760da/n1/research/openai_november_reproduction_20261201/majorana_elimination/finite_thermal_negative_ward.md
[diagonal]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/afe14cfd98714b2128ecf5cff4926120d0a760da/n1/research/openai_november_reproduction_20261201/majorana_elimination/positive_diagonal_ward_sign.md
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/d43738025b4c6b7a4e8691e8e89e557bfacc2a07/n1/research/november_b08_ward_sign_20261202
[compact]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d43738025b4c6b7a4e8691e8e89e557bfacc2a07/n1/research/november_b08_ward_sign_20261202/compact_negative_thermal.md
[uniform]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d43738025b4c6b7a4e8691e8e89e557bfacc2a07/n1/research/november_b08_ward_sign_20261202/compact_uniform_matrix_margin.md
[wide]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d43738025b4c6b7a4e8691e8e89e557bfacc2a07/n1/research/november_b08_ward_sign_20261202/wide_negative_thermal_comparator.md
[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
