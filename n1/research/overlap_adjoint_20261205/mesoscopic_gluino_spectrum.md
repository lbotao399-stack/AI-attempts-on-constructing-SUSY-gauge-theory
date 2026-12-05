# The two-ended massless gluino spectrum at shrinking physical resolution

Issue [#305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), adjoint overlap, C14. Input main `6cbc514fe0fb456001149c5a37d7fe3a40fe4b30`. Li Botao, operator. OpenAI Codex, derivation.

Take the original normalized massless gauge–Majorana vacuum on the thermal lattice of side $N=32b$, $b=3^j$, $V=N^4$, with inverse coupling $\beta/\log N$ in a fixed compact subinterval of $(0,\infty)$. Let $L$ be the largest ternary power at most $\beta^{1/128}$, so eventually $L$ divides $b$. At this level there are $M=N/L$ sites per side and $12M^4$ spin-color coordinates. For its original parallel-transported block average $Q_L$ and massless half-overlap $D$, form the physically scaled centered propagator
$$
 K_L=L^{-1} Q_L(D^{-1}-1)Q_L^* .
$$
The vacuum gives full probability to invertible $D$. At this resolution the full two-gluino covariance has the known contact $-(1+L^{-1})C^{-1}/2$ and centered part $-K_L C^{-1}$, where $C$ is the terminal charge matrix. The latter has the singular values of $K_L$. The following estimates use the original vacuum denominator. Write $n_L(t)$ for the fraction of the $12M^4$ singular values of $K_L$ greater than $t$. For **every** sequence $t\to\infty$ with $t/L\to0$,
$$
 \mathbb E_{\rm vac}\left|t^4 n_L(t)-\frac1{2\pi^2}\right|\longrightarrow0.
 \tag{1}
$$
For $|K_L|=(K_L^* K_L)^{1/2}$, with truncation by spectral calculus at the indicated growing threshold,
$$
 \mathbb E_{\rm vac}\left|
 \frac{\operatorname{Tr}\min(|K_L|,L)^4}{12M^4}
       -\frac{2}{\pi^2}\log L\right|\le C .                           \tag{2}
$$
Both endpoints are actual block rows. Here $L/N\to0$. Equation (2) also bounds the *untruncated* fourth moment from below after taking its expectation. It makes no upper estimate on the remaining tail.

## Comparing the two inverses without a lower bound on the fine gap

Use the field-dependent gauge frame obtained by parallel transport to the root of each side-$b$ cell along its actual composed blocking paths. A path to a fine site factors into the path to its side-$L$ root and the path inside that subcell. Changing the terminal root frames accordingly makes $Q_L$ exactly the flat block average. For the aligned grid all root paths avoid the seam. The reference flat operator $D(1)$ in this frame still has the antiperiodic shift. On an edge internal to a side-$b$ cell the chord of the transformed adjoint link from identity is exactly that of the loop comparing the two rooted paths with the joining edge. External edges cost at most two in operator norm. The carry count leading to equation (3) of the [row filling proof](carry_loop_filling.md) bounds the vacuum mean of the sum of the squared link chords divided by $V$ by $C(b^{-1}+\beta^{-1/4})$. It uses microscopic translation invariance of the original vacuum and $\mathbb E_{\rm vac}S_W/(4V)\le C/\beta$.

The Wilson matrices in this frame and at identity differ in squared Hilbert–Schmidt norm by at most a constant times the sum of the squared link chords, by their finite stencil. Both Hermitian Wilson matrices have gap $1/\sqrt{2}$. In their two eigenbases the sign difference multiplies each matrix entry of their difference by a divided difference of the sign of magnitude at most $\sqrt{2}$ (set it to zero at equal arguments). The half-overlap definition therefore gives
$$
 \frac{\mathbb E_{\rm vac}\|D-D(1)\|_{\rm HS}^2}{12V}
 \le C(b^{-1}+\beta^{-1/4}).                                            \tag{3}
$$
Here and below $D$ in a comparison of matrices denotes its representation in these rooted frames. [November Wilson stencil, lines 39–52](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Operator/Gap.lean#L39-L52) · [Half-overlap and Ginsparg–Wilson relation](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Overlap.lean#L52-L63)

Use the positive comparison mass $m=L^{-4}$ only inside the following estimate. Set $D_m=m+(1-m)D$. For the probe $(1-D)D_m^{-1}$ the difference between the two fields is exactly $D_m^{-1}[D(1)-D]D_m(1)^{-1}$, since $(1-D)D_m^{-1}=(D_m^{-1}-1)/(1-m)$. The overlap circle gives $|D_m|^2=m^2+(1-m^2)|D|^2$ and both inverse norms are at most $1/m$. Call the difference after compression at both ends and multiplication by $L^{-1}$ the matrix $Y$. Equation (3) gives
$$
 \frac{\mathbb E_{\rm vac}\|Y\|_{\rm HS}^2}{12M^4}
 \le C L^2m^{-4}(b^{-1}+\beta^{-1/4})\le C L^{-14}.
$$
Removing from $Y$ its singular values greater than $1/L$ costs expected rank fraction at most $C L^{-12}$.

On either field the difference between the centered inverse and the probe at a nonzero fine eigenvalue $z$ is $m(1-z)^2/[z(m+(1-m)z)]$. It has modulus at most $m/|z|^2$ since $|1-z|\le1$ and $|m+(1-m)z|\ge |z|$. For $|z|>L^{-2}$ this costs at most $1/L$ after compression and physical rescaling. The rest costs rank at most the fine spectral count through $L^{-2}$, irrespective of the inverse on that space. For either field this rank divided by $12M^4$ has vacuum mean at most
$$
 C L^4(L^{-8}+N^{-4}+\beta^{-1})\le C L^{-4}
$$
by the [local plaquette count and its summed curvature potential](plaquette_low_mode_count.md). These two rank removals and that for $Y$ express $K_L-K_L(1)$, in the common frames, as a matrix of operator norm at most $3/L$ plus a matrix of rank fraction $e(U)$ with $\mathbb E_{\rm vac} e(U)\le C L^{-4}$. The argument applies before taking a trace or expectation. For the free tail fraction $n_L^{(1)}$ the singular-value min–max principle gives, at $t>3/L$,
$$
 n_L^{(1)}(t+3/L)-e(U)\ \le\ n_L(t)\ \le\ n_L^{(1)}(t-3/L)+e(U).
 \tag{4}
$$

## Free count with both endpoints averaged

Take coarse momentum $p$ in the principal Brillouin cube on the side-$M$ Fourier grid, shifted by $\pi/M$ in time. Its fine aliases have $q=p+2\pi n$ with integer vector $n$ and $q/L$ in the fine principal cube. At that momentum the compressed, scaled symbol is the sum of $[D(1;q/L)^{-1}-1]/L$ over these aliases with weights
$$
 \prod_{\mu\ {\rm axes}}
 \left[\frac{\sin(q_\mu/2)}{L\sin(q_\mu/(2L))}\right]^2.
$$
Use the continuous factor at zero. Fourier transforming the constant magnitude $L^{-2}$ cell lift gives the two geometric sums, one for each endpoint. Coisometry makes the weights sum to one. With $k=q/L$, $a=-1+\sum_{\mu\ {\rm axes}}(1-\cos k_\mu)$ and $\omega=(a^2+|\sin k|^2)^{1/2}$, the centered fine multiplier is $-i\,\gamma\cdot\sin k/(\omega+a)$. The dot denotes contraction of the Euclidean Clifford matrices with the four real components. This follows by inversion of $[1+(a+i\gamma\cdot\sin k)/\omega]/2$. Its norm is bounded by $C/|k|$ throughout the cube: its only pole is the origin, where it differs from $-2i\gamma\cdot k/|k|^2$ by at most $C|k|$. [Donor symbol and spin multiplicities](free_anchor.md)

For $n\ne0$ one has $|q|\ge\pi$, so all the nonprincipal aliases together have scaled norm bounded by $C$. At $|p|\le1$ the principal weight differs from one by at most $C|p|^2$, uniformly in $L$, by the sine Taylor formula. Hence each free singular value at $p$ differs from $2/|p|$ by at most a constant throughout the cube, also for $|p|>1$ by boundedness there. There are twelve values per momentum. For large fixed $t_0$ and $t_0\le t\le 2L$ the count is trapped between the grid fractions in balls of radii $2/(t+C)$ and $2/(t-C)$. Cubes of side $2\pi/M$ centered on the shifted grid enclose each ball up to a radial error $2\pi/M$. The Euclidean four-ball of radius $s$ has normalized volume $s^4/(32\pi^2)$ in the Brillouin cube. In particular
$$
 \left|n_L^{(1)}(t)-\frac1{2\pi^2t^4}\right|
 \le C\left(t^{-5}+M^{-1}t^{-3}+M^{-4}\right).
$$
Combining with (4), including its shifts in $t$, bounds $\mathbb E_{\rm vac}|n_L(t)-1/(2\pi^2t^4)|$ by this right side plus $CL^{-4}$ for $2t_0\le t\le L$. This proves (1). Integrate against $4t^3\,dt$ through $L$, using $0\le n_L(t)\le1$ on the fixed initial interval. The errors contribute at most $C(1+L/M+L^4/M^4)$ and the leading term contributes $(2/\pi^2)\log L$ up to a fixed constant. The layer-cake formula for each singular value gives (2).

The comparison loses rank as a fraction of $12M^4$. At the fixed physical terminal grid $L=b$, this estimate does not control even one surviving quartet. The cutoff-uniform terminal normalization, the global-supersymmetry-ghost master equation and the continuum theory remain open.

Signed by OpenAI Codex.
