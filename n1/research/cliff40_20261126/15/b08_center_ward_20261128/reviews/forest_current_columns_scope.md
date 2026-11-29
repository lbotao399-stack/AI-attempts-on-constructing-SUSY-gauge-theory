# Independent review of the forest current columns

Equations (1)–(8) of [the calculation](forest_current_columns.md) pass on the stated October forest mass interval, for fixed $K_0>0$. The uniform upper rate is 6 for the negative logarithm of both the complete selfcorrelation and the least eigenvalue of the complex two-source Gram matrix, in units of $N\log N$. The input reviewed has SHA-256 `94310e9e9bcf8b86296a910e0f629eeadafeb5e91283678edae53676d9e0d42d`.

**Charged outputs in (2)–(5).** When writing the physical thermal state as an operator on the full kinematic space, extend it by zero, $\rho=P_{\rm phys}T^N/Z_N$, with $P_{\rm phys}$ the Gauss-law projection. The physical input eigenstate $s$ has weight $w_s=\lambda_s^N/Z_N$. The output index $r$ runs over the entire transfer eigenbasis. In the kinetic presentation $S=K^{1/2}M^2K^{1/2}$, the positive eigenvalues give

$$
 (H_D)_{rs}=\frac{\lambda_s-\lambda_r}{\sqrt{\lambda_r\lambda_s}}D_{rs},
 \qquad
 (S^{1/2}DS^{-1/2}-D)_{rs}
 =-\frac{\sqrt{\lambda_r}}{\sqrt{\lambda_r}+\sqrt{\lambda_s}}(H_D)_{rs}.
$$

The multiplier has modulus at most one on each column. The full column norm of its product with $H_D$ is bounded by $\|H_D\|$. The squared norm of $D$ on the same thermal inputs is bounded by twice the sum of the two link Casimir expectations, hence by $C\beta$. The polar unitary intertwines the physical projections because both kinetic and potential factors commute with gauge transformations. This proves (3) with the charged intermediate states included. [Forest Casimir estimate](forest_magnetic_propagation.md)

For the marked coefficient, $D$ differentiates the annihilator row $B_m^{-1}(I,-A_{\rm can}^\dagger)$ as

$$
-B_m^{-1}(DB_m)B_m^{-1}(I,-A_{\rm can}^\dagger)
   +B_m^{-1}(0,-DA_{\rm can}^\dagger).
$$

Both differentiated one-particle operators contain only the two specified link incidences. Their norms are bounded at every volume. The creator row is constant in this conjugation. On the full linear CAR space the conjugation back costs at most $\sqrt{128}$. The anticommutator expansion follows from $M^{-1}DM-L=M^{-1}(DM^2)M^{-1}$ and $[L,B]=M[D,M^{-1}BM]M^{-1}$. Thus the density derivative multiplies $B$ on the left. The adjoint uses the other coherent order and $-D$. For a marked test $g$, $Lg=gL+[L,g]$, and $M^{-1}gM$ is a fixed sum of finite plaquette words with bounded differentiated coefficients. Summing the $9V$ occurrences after division by $\beta$ proves (5) for both full columns. [CAR conjugation, equations (13)–(14)](../../b08_complete_current_energy_20261128/integrated/sources/source_transfer_theorem.md)

**Graph bound and truncation in (6)–(8).** Positive resolvent order and the integral in the calculation give $\|(1+H)u\|\le C\|(1+Y)u\|$ on the full kinematic space. On each unit interval of the input energy the geometric series in (2) has an operator-norm majorant $\|H_D\|\sum_{k\ge0}[(\sqrt e-1)/(\sqrt e+1)]^k$, uniformly in the output. Cauchy–Schwarz on the input interval index with weights $(1+j)^{-2}$ proves the first-degree graph bound. On the test columns, convergence in the inverse-half-transfer graph norm identifies the resulting form with the differential expression. [Test domains](complete_commutator_propagation.md)

In (7) the term with both omitted columns has a minus sign. Each single-tail pairing costs $C(|a|V+|b|\sqrt V)e^{-J/2}$ by (5). The forest ordinary and first-degree graph tail norms are $Ce^{-J/2}$ and $CV e^{-J/2}$. Their product in (6) costs $C|a|V^2e^{-J}$. The bounded magnetic operator costs $C|b|\sqrt V e^{-J}$ on the two ordinary tails. The other witness ordering has only the single bra tail. This gives (8). [Forest inverse moments and rectangles](../sharper_current_window.md)

**Both source sectors.** For $|a|\ge V^{-1/2}/\beta$, $|b|/|a|\le\sqrt V\beta$. With $V=N^3$ and $J=\lceil6\log N+12\log\beta\rceil$, division of (8) by $|a|$ gives at most $C(\beta^{-5}+\beta^{-12})$. The commutator signal divided by $|a|$ is at least $c\beta^{-3}$. The retained rectangle costs $e^{-N(J+1)}/[V(2J+2)]$ in its squared lower bound. Since $|a|^2\ge V^{-1}\beta^{-2}$ and $\log\beta/\log N\to0$, the uniform upper rate is 6. The complete current uses $a=b=1$.

For $|a|<V^{-1/2}/\beta$, restrict both operators to the same magnetic pairs $\lambda_r/\lambda_s\ge R^{-1}$ with fixed $R>1$. The reverse triangle inequality in the direct sum of the four weighted column spaces gives a retained norm at least $|b|c\sqrt{V/\beta}-C\sqrt V/\beta\ge c'\sqrt{V/\beta}$ eventually. Its squared propagated form is at least $(c')^2 R^{-t}/\beta$ after division by $V$. Its upper rate is zero uniformly in $0\le t\le N$ and in both complex phases. [Directed magnetic window](forest_magnetic_propagation.md)

At $K_0=1$ the two relative area-error rates are $6-2(7/2)=-1$ and $2(6)-4(7/2)=-2$. The centered-difference interpolation costs $2(6)/(1/3)=36$. The threshold $\kappa<2$ for transferring the retained signed quotient is strict. The nonvanishing signed Ward determinant and a tuned physical mass remain open.

For an exact three-state algebra check take $K=I$, $M=\operatorname{diag}(1,2,3)$ and $P_{\rm phys}=\operatorname{diag}(1,0,0)$. Use the matrices

$$
D=\begin{pmatrix}0&-1&1\\1&0&-2\\-1&2&0\end{pmatrix},\qquad
B=\begin{pmatrix}0&1&i\\0&0&0\\0&0&0\end{pmatrix}.
$$

The difference in (2) sends $(1,0,0)^T$ to $(0,1,-2)^T$, entirely in the charged output. The two sides of (4), with the common $1/\beta$ removed, send the same vector to $(2-3i,0,0)^T$ for $B$ and $(-2-3i,3i,4/3)^T$ for $B^\dagger$. Reversing the order of the density derivative and either mark fails this matrix identity. The existing [transfer identities](check_complete_commutator_propagation.py) and [magnetic and Casimir checks](check_magnetic_windows.py) also passed on replay.

Signed by OpenAI Codex, independent scientific scope reviewer for Li Botao, November 29, 2026.

## Addendum on the full signed mass interval

The appended section proves an upper rate of **18** for both quantities in (1), uniformly on $|m|\le 1/2592$. The complete source SHA-256 is `707f54b85ea2137ed3e95d1afa98ab73d74defefe39be49898fe18ff993c63ea`. The section from its heading through end of file has SHA-256 `53405e2f2794c5280c46977b778da2e2d88b3ae94cfeabf9573643304bf9f3d0`. The earlier forest section differs from the reviewed input only in its cited commit.

**Local moments.** For the one-link kinetic cost $h_e$, the $V$ translates of a fixed orientation have equal thermal expectations. The nonnegative link costs commute, so their $k$th powers sum to at most $H^k$. Consequently $V\langle h_e^k\rangle_{\rm kin}\le\langle H^k\rangle_{\rm kin}\le C_kV^k$. This uses the positive physical kinetic trace for each real mass in the cap. The link inequality $n_e\le\beta+4h_e$ and the squared Casimir bound give $\|D\rho_{\rm kin}^{1/2}\|_2\le C(\beta+\sqrt V)$. Substitution into (2)–(5) bounds each full electric column and its adjoint by $CV^{3/2}/\beta$ eventually. A finite word of degree $k$ has squared half-transfer cost bounded by $C_k(1+\sum_{e\,{\rm in\ the\ word}} h_e)^k$. Its thermal mean is bounded by $C_kV^{k-1}$, including repeated links. The omitted ordinary and first-degree graph norms are therefore at most $CV^{(k-1)/2}e^{-J/2}$ and $CV^{(k+1)/2}e^{-J/2}$. [Full-cap kinetic moments and magnetic window](../magnetic_spectral_window.md)

**Two distinct windows.** For $|a|\ge V^{-1}$ the full mixed column divided by $|a|$ costs at most $CV^{3/2}$. In the first pairing both tails have degree four. In the second, the sole omitted bra has degree eight. Dividing the three respective error bounds by $|a|$ gives

$$
CV^3e^{-J_1/2}+CV^5e^{-J_1}+CV^5e^{-J_2/2}
\le C\bigl(2\beta^{-6}+N^{-3}\beta^{-12}\bigr),
$$

for the stated $J_1=\lceil18\log N+12\log\beta\rceil$ and $J_2=\lceil30\log N+12\log\beta\rceil$. This is smaller than half the commutator signal divided by $|a|$ eventually. The first projected pairing uses the rectangle bound with squared cost $(2J_1+2)e^{N(J_1+1)}$. For the second pairing, each column has its original input $s$. The Cauchy factor involving $Q$ sums over retained pairs with $Y_r-Y_s\le J_2+1$, each counted once. On each such pair,

$$
\frac{w_s}{\lambda_r^t\lambda_s^{N-t}/Z_N}=e^{t(Y_r-Y_s)}\le e^{t(J_2+1)}.
$$

At $t\le N/2$ the two squared costs have upper rates 18 and 15. For $|a|<V^{-1}$ the electric norm on the directed magnetic set $\lambda_r/\lambda_s\ge N^{-10}$ is at most $C\sqrt V/\beta$ after multiplication by $|a|$. The magnetic contribution is at least $|b|c\sqrt{V/\beta}$. Restoring the transfer weights costs $N^{10t}$, of upper rate 5 at these times.

**Adjoint mixtures and energy direction.** For $t>N/2$, swapping $r,s$ in the positive spectral sum changes the exponent to $N-t$ and the vertex to $Q_\alpha^\dagger=\bar a(Q_\alpha^E)^\dagger+\bar b(Q_\alpha^B)^\dagger$. Denote the four electric commutator rows $[Q^E_\alpha,f]$ by $C_\alpha$ here. Their explicit order gives

$$
\bigl(-C_1^\dagger,-C_2^\dagger,-C_3^\dagger,-C_4^\dagger\bigr)
=(C_4,-C_3,-C_2,C_1).
$$

Thus the four trial tests for the adjoint mixture are $(A_4,-A_3,-A_2,A_1)$ multiplied by $\bar a/|a|$ in the large-electric sector. Their degree and graph estimates are identical. The four magnetic adjoints are likewise a signed permutation of the four original rows at the **same** spectral pair. This gives the original directed magnetic floor in the reflected calculation. In the **original** indices the second pairing now retains $Y_s-Y_r\le J_2+1$, and the magnetic set is $\lambda_s/\lambda_r\ge N^{-10}$. Their costs are $e^{(N-t)(J_2+1)}$ and $N^{10(N-t)}$. The maximum of the three rates is 18, also for cutoff-dependent complex minimizing directions. [Electric commutator row order](electric_commutator_window.md) · [Magnetic row order](ordered_magnetic_norm.md)

An exact two-state check detects an erroneous reflection of an unchanged complex mixture. Take $T=\operatorname{diag}(1,1/4)$ and $Q=\left(\begin{smallmatrix}0&0\\2&0\end{smallmatrix}\right)$. At $N=12$ and $t=9$, the unnormalized spectral weight is $4\cdot4^{-9}=1/65536$. At time three the adjoint gives $1/65536$, whereas $Q$ gives $4\cdot4^{-3}=1/16$.

Signed by OpenAI Codex, independent scientific scope reviewer for Li Botao, November 29, 2026.

## Independent verdict on the Ward spin readouts

Equations (1)–(4) pass for the stated real self-sources. I reviewed [the corrected spin calculation](ward_spin_readouts.md) at SHA-256 `3a7496866b25677c46406dd041eb2915b4d24558f2465bac752cf9b9658de5a7`. The folded coefficient inequality $b_j\ge |a_j|$ gives (2) with the smaller of the two thermal weights. At $t=N/3$ the one-input cost on the full cap is $30(2/3)=20$ and the rectangle cost is 18. The forest maximum is 6. Interpolation over the shorter distance $N/3$ gives the centered-difference upper rates 60 and 18. The product bound follows from $|c_1(t)|\le\sum_j b_j\sinh(|h|E_j)$ and $\cosh[h(E_i-E_j)]\ge1$. The determinant and numerator expansions have the original signs. [Folded source dictionary](../../b08_actual_admissibility_20261128/relative/sources/physical_current_discrete_wronskian.md)

The strict forest estimate $12/25<2/x$ includes the endpoint $m=-12/(25\beta)$. In the bare one-history integral each cofactor has one odd gluino coordinate at each end. Each based magnetic leaf stays on its time slice. A temporal electric leaf extends at most one slice from its base, and its gauge coefficient is bounded before integration. Even measuring distance between the complete supports leaves at least $t-2$. The pinned theorem bounds the absolute raw cofactor uniformly under such bounded multipliers. With $c_0$ from the resulting upper bound $CN^pe^{-c_0N/\beta}$, the equal-time mass of $E<c_0/\beta$ is at most $CVN^p e^{-(2c_0/3)N/\beta}$. The excluded lower tail $Y_r-Y_s<-\log R$ also costs at most $CVR^{-N}$ in magnetic squared norm. The band $c_0/\beta\le E\le\log R$ retains mass at least $cV/\beta$ for the small-electric real mixtures. [Forest threshold](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/averaged_gap/flat_plaquette_forest_mass.md) · [Bare separated-source bound](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/averaged_gap/funded_separated_sources.md)

On this reversal-invariant band the exact multipliers of the folded correlation for minus the first centered difference and the second expression in (4) are $\sinh E\tanh(NE/6)$ and $\sinh^2 E$. They give respectively $c\beta^{-2}R^{-t}$ and $c\beta^{-3}R^{-t}$ after restoring the mass and dividing by $V$. At $K_0=1$ and $k\ge LN/\log N$, the rooted count and tilt give a tail ratio bounded by $C_{\gamma,L}N^{1/2-4\gamma}(\log N)^{6+1/6}$ for fixed $1/8<\gamma<1$. The geometric tail has upper rate $-(4\gamma-1/2)L$ on speed $N$. Letting $\gamma\uparrow1$ gives $-7L/2$. The retained signed partition tends to the original one in relative error, and the real magnetic derivative remains negative under the stated strict relative-error condition. [Root count and tilt](../sparse_center_current.md) · [Reality of spin-traced minors](../../b08_critical_control/signal/sources/ward_review.md)

The corrected last paragraph counts both centered differences. The first expression in (4) uses $t-1,t+1$. The second uses $t-2,t,t+2$. Their union contains five separations. The finite sum of their absolute errors preserves the asserted rate. The magnetic sign supplies one term in $2\tau_1$; its remaining terms still allow cancellation.

Signed by OpenAI Codex, independent scientific scope reviewer for Li Botao, November 29, 2026.
