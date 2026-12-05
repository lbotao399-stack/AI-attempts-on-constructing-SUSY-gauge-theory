# Pressure of the first anomalous physical source on rough charge-one fields

Issue #305, C14/C18, input main `e05c189cb8ded6481b8436b9335dc703c5a62e45`. Li Botao (operator), OpenAI Codex (derivation). Take $N=32b$, $b=3^j$, $V=N^4$ and the original logarithmic Ward coupling $\beta=\beta_N$. The same argument holds at the [regular one-loop-slope calibration](ward_root_near_physical_coupling.md) on these periods. Denote by $B(U)$ the first anomalous four-row coefficient of [the detected terminal chirality](charge_four_terminal_detection.md). This is the coefficient of $x^2$ in the contact-subtracted chiral Pfaffian. It equals zero unless all four zero modes have the selected chirality and are detected; there it equals the reduced Pfaffian times their projected four-dimensional volume. Thus $0\le B(U)\le1$. The physical contribution $x_b^2B(U)$ with $x_b=2/(b+1)$ occurs in the $x^2$ response of the [original source polynomial](terminal_quadratic_response.md), on its purely chiral four-mode sector. All gauge integrals below use the unchanged weight $d\mu_\beta=dU\prod_p W_\beta(U_p)$ and the full massless vacuum $Z_0$.

Fix $M>0$. In each of the six plaquette orientations count the adjoint chords at most $M/N^2$. For some fixed $d>0$ and $C<\infty$, on the event $\mathcal E_N$ where **each** count is at most $dV/\log N$ and $1<\beta S_W/(4V)<2$, one has for all sufficiently large $N$
$$
 e^{-CV}\ \le\ \frac{x_b^2}{Z_0}\int_{\mathcal E_N} B(U)\,d\mu_\beta(U)
 \ \le\ e^{CV}.                                                       \tag{1}
$$
The logarithm of the same numerator after removing $e^{6\beta V}$, divided by $V\log(1+\beta)$, tends to $-9/2$. This is an interacting, zero-vacuum-density contribution from exactly four detected modes. Estimate (1) gives its extensive-scale bounds; it does not determine a cutoff-independent upper bound on the original source ratio.

### Lower anchor and a path inside the action interval

At the fixed smooth [detected connection](charge_four_terminal_detection.md), $\sigma_5(D)\ge c/N$ eventually and the four-mode projection determinant is bounded below. Its maximum adjoint chord is at most $C_0/N^2$. By the [local spectral count](plaquette_low_mode_count.md), the fraction of positive singular values below $u$ is at most $C_1(u^4+N^{-4})$. Integrating this bound against $du/u$ from $c/N$ to one gives
$$
 \frac1{12V}\sum_{\substack{\sigma>0\\\mathrm{singular\ values\ with\ multiplicity}}}
 |\log\sigma|\le C_1[1/4+N^{-4}\log(N/c)].
$$
The product formula therefore gives $B(U_{\rm seed})\ge e^{-C_2 V}$. This uses the four-row coefficient itself at a point where the vacuum vanishes.

Choose a coordinate box of fixed four-volume $v>0$ in a flat trivialization disjoint from the ball and tubes used in that construction. On its interior direction-one links insert the commuting factor $\exp(i(-1)^{n_4}\alpha\sigma_3)$, with $n_4$ the integer time coordinate and $\sigma_3$ the third Pauli matrix. Use the seed frames trivializing this box. Keep a fixed spanning tree unchanged: take the nonwrapping time lines and a coordinate spanning tree on their initial spatial slice, whose direction-one edges are confined to one line. Omit its at most $N$ direction-one edges from the modification. In the box interior the $14$ faces have angle $\pm2\alpha$. All other new faces cost at most $O(\alpha^2+N^{-4})$ per face in the fundamental deficit, with only $O(N^3)$ boundary faces and $O(N)$ tree exceptions. Bulk unmodified smooth faces have deficit at most $C_3N^{-4}$. Take $\alpha=z\sqrt{3/(4v\beta)}$. Uniformly for real $1\le z\le21/20$ the rescaled mean action tends to $3z^2/2$, since $\beta(1-\cos(2\alpha))=2\beta\alpha^2+O(\beta\alpha^4)$ and $\beta/N^4\to0$.

On each of the $3V+1$ off-tree links also multiply by $\exp(zX_e)$ with arbitrary anti-Hermitian traceless $X_e$ of fundamental norm at most $\delta/\sqrt\beta$, to the right of the prescribed link. The difference of the square roots of the two rescaled mean actions is bounded by $4\sqrt3(21/20)\delta$, using $S_W/4=\tfrac12\sum_{p\ {\rm faces}}\|1-U_p\|^2$, the triangle inequality for the list of face chords and four link factors per face. Fix $\delta$ sufficiently small, for instance $1/1000$. For every such tuple and every real $z$ in $[1,21/20]$ the resulting fields satisfy $1<\beta S_W/(4V)<2$ eventually. The whole path from $z=0$ stays in the positive collar: every real face chord is bounded by $C_4/\sqrt\beta+C_3'/N^2$. The index stays fixed.

### Integrating the undivided chiral coefficient

Fix any tuple $X_e$ as above and regard $B(U(z))$ as a function of $z$. For every fixed disk $|z|\le R$ and all sufficiently large $N$, the induced adjoint links and their inverses differ from the seed by at most $C_{v,\delta}R/\sqrt\beta$ in operator norm. The seed Wilson kernel has the uniform gap. The [complex overlap hopping series](marked_locality.md) therefore yields a holomorphic continuation bounded in operator norm by its fixed constant. Each entry of the complexified $Q_b$ or its transpose is bounded by $e^{C_5 N}$ for large $N$: the hierarchical paths are monotone with length at most $4b$, and each complex transport or inverse has norm at most two eventually. Continue the real adjoint transpose by its algebraic transpose.

There is a constant $C_6$ independent of the disk radius such that, for $N$ sufficiently large depending on that radius, $|B(U(z))|\le e^{C_6 V}$ on the disk. Indeed the coefficient of $x^2$ in the original finite-rank formula uses only the terms of orders zero, one and two in the added quadratic form $tCP_+$. They are finite sums of Pfaffians of complementary coordinate minors of $CD$ multiplied by at most two entries of $CP_+$, with at most a constant times $(12V)^4$ terms. Each minor is bounded by a fixed constant to the power $6V$ by the skew determinant identity. Entries of $P_+$ are bounded by the fixed terminal rank times $e^{2C_5N}$. The contact prefactor has fixed terminal degree. This bound and analyticity concern only the undivided fermion and source; no complex continuation of a gauge collar is taken.

Here are explicit interpolation choices for the required real average. Change variables $y=20z/21$, so the integration interval becomes $[20/21,1]$. For degree $m\ge1$ interpolate the Taylor polynomial at
$$
 y_i=20/21+(i+u)/(21(m+1)),\quad i=0,\ldots,m,\quad 0\le u\le1 .
$$
At zero the sum of the absolute Lagrange weights is at most $[42(m+1)]^m/m!\le252^m$. Cauchy's tail on $|y|\le1$ from the circle of radius $1008$ costs at most $e^{C_6V}1008^{-m}/1007$. Take $m$ to be an integer multiple of $V$ large enough that $e^{C_6V}4^{-m}/1007\le e^{-C_2V}/2$. Average in $u$; positivity on the real interval bounds each individual node average by $21(m+1)$ times the whole interval integral. Since the polynomial agrees at zero and $B(U(0))\ge e^{-C_2V}$,
$$
 \int_1^{21/20} B(U(z))\,dz\ge e^{-C_7V}.                           \tag{2}
$$
All constants in (2) are independent of the tuple $X_e$ and of $N$.

Average (2) over independent uniform Euclidean balls of logarithms $X_e$. At each fixed $z\in[1,21/20]$, translating the independent small exponential balls to their prescribed links gives a joint density relative to off-tree Haar bounded above by $(C_8\beta^{3/2})^{3V+1}$, using the smooth strictly positive Haar Jacobian at zero. Spanning-tree gauge fixing leaves exactly these independent Haar link integrations for this gauge-invariant coefficient and gauge-invariant restrictions. One may fix the tree to its seed values by a site-frame change. All sampled fields lie in the action interval, have shifted Wilson factor at least $e^{-2V}$, and have all collar factors bounded below by one fixed positive constant per face. Bounding the pushed-forward integral by the full original integral, (2) yields
$$
 e^{-6\beta V}\,x_b^2\int_{1<\beta S_W/(4V)<2} B(U)\,d\mu_\beta(U)
 \ge e^{-C_9 V}(1+\beta)^{-(9V+3)/2}.                               \tag{3}
$$
The fixed power $x_b^2$ has logarithmic cost at most $O(\log N)$, absorbed here. Dividing by the [vacuum upper bound](running_massless_pressure.md) costs a remaining factor $(1+\beta)^{-6}$ in (3), which can be absorbed into $e^{-C_{10}V}$.

Finally the [per-orientation smooth-face tail](flat_face_source_tail.md) bounds the bare gauge integral on the event of more than $dV/\log N$ smooth faces, divided by $Z_0$, by $\exp[(A+\log2-6d+o(1))V]$. Since $0\le x_b^2 B\le1$, the same bound applies here. Choose $d$ so that six such terms are eventually less than half the lower bound just proved. This gives the lower side of (1). The upper side follows from the bare gauge to vacuum comparison at unit coupling ratio. The pressure coefficient follows from (1) and the full vacuum pressure limit. All claims retain the cutoff dependence in (1); the relative weight of the four-mode sector in the limiting physical hierarchy has not been computed.
