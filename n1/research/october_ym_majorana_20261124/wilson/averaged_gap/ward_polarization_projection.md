# Recovering the electric Ward derivative from measured source squares

Issue 149, Wilson–Majorana B08.3. Li Botao and OpenAI Codex, input `e131db62866d97523afe831dbfd871a19accf792`. Use the original thermal torus, signed vacuum $Z_N$, temporal spin $\sigma$ and centered time difference $\partial$. The physical cut is $t=N/3$. Write $p_\sigma$ for the full square and $h_\sigma$ for the real electric–full entry. Polarization gives $2h_\sigma=p_\sigma+G_{\sigma,EE}-G_{\sigma,BB}$. Set $a_\sigma=-\partial p_\sigma(t)$ and $z_\sigma=-\partial h_\sigma(t)$. The [original fit][fit] gives, for each trial mass value $q$,
$$
 \frac{\widehat\delta}{2Z_N^2}=p_+z_-+p_-z_+,
 \qquad
 \frac{P-q\widehat\delta}{2Z_N^2}
 =(a_+-q p_+)z_--(a_-+q p_-)z_+.
 \tag{1}
$$
The undifferentiated full squares here are at $t$. Each measured electric error occurs once in the contrast, including when testing an interval for the fitted mass $P/\widehat\delta$.

**Finite projection.** In the [thermal Gram representation][transfer] at a separated integer base gap $b$, write $F$ and $E$ for the full and electric source vectors in one spin; these letters in the following calculation denote source vectors. Use the real part of the Hilbert pairing. An additional time step acts by the positive spectral multiplier $x$, equal to the exponential of minus the signed transition energy. The vector paired with $E$ to obtain $z_\sigma$ is
$$
 x^{t-b}(x^{-1}-x)F/2 .
$$
Choose a finite list of columns $x^i F$ or $x^i E$ with integer $i$ so all the following readings are separated. The Gram entry for columns $i,j$ is the corresponding full, mixed or electric square entry at $b+i+j$. Pairing a column at $i$ with $E$ reads the marked entry at $b+i$. Pairing it with the target reads half the difference of its full-source entries at $t+i-1,t+i+1$. The target square is
$$
 [p_\sigma(2t-b-2)-2p_\sigma(2t-b)+p_\sigma(2t-b+2)]/4 .
$$
Let $H$ be the column Gram, $h$ the electric pairing column, $w$ the target pairing column and $S$ this last squared norm. Subtract two arbitrary real trial combinations with coefficient columns $v,u$ from the electric and target vectors respectively. Cauchy–Schwarz gives
$$
 \big|z_\sigma-v^Tw-u^Th+v^THu\big|^2
 \le [G_{\sigma,EE}(b)-2v^Th+v^THv]\,[S-2u^Tw+u^THu].
 \tag{2}
$$
Orthogonal projection minimizes the two squared residuals separately. If $H$ is singular its null combinations vanish in the measured Hilbert space, so $Hv=h$ and $Hu=w$ are consistent for exact inputs. Any finite trial coefficients give (2), including coefficients computed at a reference and then held fixed on interval data. Inserting the two spin intervals into (1) retains both independent physical histories. A unit terminal mark in the [October gauge push](../../october/OctoberMarkedPushIntegral.lean) preserves each fine integral before taking products.

**Twenty-four finite endpoint tests.** Take $m=\pm1/2592$ and every $3\mid N$ from 39 through 72. Suppose each queried divided square $X/g^2$ lies within the following relative tolerance of its compact reference. The required electric and magnetic inputs stop at $t-1$, except at $N=39$, negative mass, where they stop at $t$. The full-current square also enters at later gaps. The test gives
$$
 \frac{\widehat\delta}{Z_N^2g^4}>10^{-13},\qquad
 \operatorname{sgn}(m)\frac{P}{\widehat\delta}>10^{-5}.
$$

| Period | 39, 42 | 45 | 48, 51, 54, 57, 60, 63, 66, 69, 72 |
|---|---:|---:|---:|
| Relative tolerance on the queried squares | $2^{-24}$ | $2^{-22}$ | $2^{-20}$ |

The [384-bit Arb verifier](check_ward_polarization_projection.py) evaluates the [complete compact reference](reflected_compact_endpoint_certificate.md), including the compact harmonic term. It chooses dyadic trial coefficients from the midpoints of the two reference solves, then evaluates (2) on outward-rounded input intervals before forming (1). Across the 24 cases the smallest lower bound, rounded down in units of $10^{-19}$, for $[\operatorname{sgn}(m)P-10^{-5}\widehat\delta]/(Z_N^2g^4)$ is 388. As a separate check every predicted mixed derivative interval contains the direct compact Fourier derivative with its withheld $t+1$ entry. Run `python3 -B check_ward_polarization_projection.py` with python-flint 0.9.0. The positive fixed-period compact limit implies the hypotheses for sufficiently small coupling on this finite set. Determining a common threshold for an unbounded running sequence requires physical input estimates. [Independent AI review](ward_polarization_projection_review.md)

**Precision at the physical cut of the actual positive-mass ensemble.** Fix $m=1/2592$, $M=\log(1+m)$, $g^2=4/\beta=K/\log N$. At base $b=t$ take the full columns with powers $0,-1,\ldots,-d$. For $y=x^{-1}$ the target multiplier is $(y-y^{-1})/2$. Approximate $y^{-1}$ by $e^{-M}$ times the first $d+1$ terms of the geometric expansion in $1-e^{-M}y$. For $d\ge1$ the linear term $y$ is exactly available. The squared multiplier error is
$$
 \frac{1}{4y^2}|1-e^{-M}y|^{2d+2}.
$$
For $\ell=\lfloor\beta^p\rfloor$, $0<p<1/72$, in the band $|\log y-M|\le48/\ell$ the error is at most $e^{-2M+96/\ell}(e^{48/\ell}-1)^{2d+2}/4$. Outside the band the integrand is bounded by $(y^{-2}+e^{-(2d+2)M}y^{2d})/4$. Its integral therefore uses the discarded full spectral masses at $t+2$ and $t-2d$. Comparison at a further $\lfloor N/7\rfloor-2$ steps in either direction gives upper bound $C_mg^2e^{-Mt}\exp[-48(\lfloor N/7\rfloor-2)/\ell]$ after the tilt factors cancel. These cuts are separated and below the midpoint for $d=o(N)$. This is the [shifted mass calculation](positive_mass_shifted_curvature.md) applied directly at the two offsets. The [Gram floor](positive_mass_ribbon_window.md) at $t$ costs at most $(\log160)/3$ at speed $N/\ell$ when dividing by $p_\sigma(t)$.

Take $d=\lceil N/(\ell\log\ell)\rceil$. In units of $p_\sigma(t)$ the squared target residual thus has upper logarithmic rate at most $-2$ at speed $N/\ell$. The original electric square divided by $p_\sigma(t)$ has upper rate at most $(\log160)/3$ by the same floor and the massive sheet upper bound. Equation (2), even with zero electric trial, consequently recovers $z_\sigma/p_\sigma$ with error of upper rate $-1+(\log160)/6<0$. Since $a_\sigma/p_\sigma\to\sinh M$, both original products in units $Z_N^2 p_+p_-$ inherit this rate for exact inputs. The [earlier-time calculation](ward_earlier_time_slabs.md) gives explicit input precision when all marked and full readings must be taken strictly before the cut.

[fit]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/positive_mass_spin_order.md
[transfer]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/physical_ward_secants.md
