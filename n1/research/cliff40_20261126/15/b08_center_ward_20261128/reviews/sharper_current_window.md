# Independent review of the two-arc spectral window

Issue [149](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/149), Cliff40 15, Wilson–Majorana B08.3. Input scientific commit `d3cc28ae64e5c5168b384c188b6ff6170cb71083` and the [complete current form and tests](complete_commutator_propagation.md). Human operator Li Botao. Independent AI reviewer OpenAI Codex, transfer review. Write $V=N^3$, $Y_r=\log(C_T/\lambda_r)$ for the physical transfer eigenvalues, $w_s=\lambda_s^N/Z_N$ for the original vacuum weights, and $\beta=4\log N/K_0$ with fixed $K_0>0$.

**Both arcs at once.** Take $\Pi_b$ on $b\le Y<b+1$ for nonnegative integer $b$ and $P_b$ on $b-J\le Y<b+J+1$, with $J$ a positive integer. With $g=f$ or $I$ and $\rho=T^N/Z_N$, the positive order $g\Pi_b\rho\Pi_b g^\dagger\le w_{\max,b}\|g\|^2 I$ yields
$$
 \|P_b QP_b g\Pi_b\rho^{1/2}\|_2^2
 \le \|g\|^2\sum_{r,u\in P_b}w_{\max,b}|Q_{ru}|^2.
$$
Every term satisfies $w_{\max,b}\le e^{N(J+1)}\lambda_r^t\lambda_u^{N-t}/Z_N$ for all $0\le t\le N$: its numerator is at most $C_T^N e^{-bN}/Z_N$, and both output energies are below $b+J+1$. A given pair $(r,u)$ belongs to at most $2J+2$ such rectangles. Thus the squared bound costs $(2J+2)e^{N(J+1)}$ times the original propagated squared norm. Both commutator placements use this same estimate, with the bounded first Cauchy factor from the earlier proof. There is no additional $e^{tJ}$.

**Tails.** For $g=f,A_\alpha,fA_\alpha$ put $M_s=\sum_r|g_{rs}|^2e^{Y_r-Y_s}$. The finite-word estimate gives $M_s\le C(1+Y_s)^8$ individually on the full cap. On the forest interval its vacuum mean is bounded uniformly. Indeed each fixed word has at most eight fundamental matrix factors on four plaquette links. For each representation offset the squared kinetic half-conjugation factor is at most $C(1+\sum_{e\in p}(n_e+10)/\beta)^8$; both multiplicities on a repeated edge enter this bound. One uses the fixed number of offsets and [the local Casimir moments at $k=4$](forest_magnetic_propagation.md). Kinetic fibers of the canonical operators are constant. This argument only needs an order-one bound and uses no factorization of link moments.

The untruncated squared graph norm $\sum_{r,s}w_s(1+Y_r)^4|g_{rs}|^2$ is at most $CV^4$. At each input with $Y_s=y$, the nonnegative tail of $Y_r-y>z$ in the coefficient measure has bound $\min(\|g\|^2,C(1+y)^8e^{-z})$. Integrating after $8\log(1+y)+O(1)$ controls the conditional fourth moment by $C(1+y)^4$; the original thermal fourth moment is $O(V^4)$.

For the omitted upper tail $Y_r-Y_s\ge J\ge5$ the maximum of $(1+y+z)^4e^{-z}$ at $z\ge J$ is its value at $J$. On the inputs $Y_s\le MV$, for fixed large $M$ and $J=O(\log N)$, the squared graph tail thus costs $C V^4 e^{-J}\sum_s w_s M_s$; the squared ordinary tail costs $C e^{-J}\sum_s w_s M_s$. For $Y_s>MV$ combine the individual polynomial moment and $\sum_s w_s e^{Y_s}\le e^{C V}$ to obtain an exponentially small remainder. The omitted lower tail $Y_s-Y_r\ge J$ satisfies $w_s\le e^{-NJ}w_r$ and $\sum_s|g_{rs}|^2\le\|g^\dagger\|^2$. Taking square roots gives the graph and ordinary tail factors $O(V^2 e^{-J/2}), O(e^{-J/2})$ on the forest interval; on the full cap multiply each by $O(V^4)$ since $\sum_s w_s M_s\le CV^8$. The complete current form costs $CV$ times one graph norm and one ordinary norm. The omitted scalar pairing therefore costs $O(V^3 e^{-J/2})$ on the forest and $O(V^7 e^{-J/2})$ on the full cap.

**Exponents.** For the complete current the original scalar pairing is at least $c\beta^{-3}$. For a unit complex combination $aQ^E+bQ^B$ it is at least $c|a|\beta^{-3}$ after the phase choice in the [Gram argument](../electric_magnetic_gram.md). If $|a|\ge N^{-15/2}/\beta$, take
$$
 J=\lceil H\log N+12\log\beta\rceil,\qquad
 \begin{array}{c|cc}
 H&\text{complete current}&\text{two-source Gram minimum}\\ \hline
 \text{October forest interval}&18&33\\
 \text{entire signed cap}&42&57
 \end{array}
$$
where the fixed-current column does not require the split in $a$. At each listed value the omitted error is smaller than half the signal for all sufficiently large cutoffs, since the extra logarithm produces $\beta^{-6}$. The rectangle factor $2J+2$, the original $1/V$, and all fixed powers of $N,\beta$ outside $e^{-N(J+1)}$ vanish in logarithmic units $N\log N$.

When $|a|<N^{-15/2}/\beta$, restrict the electric and magnetic sources to the same set of matrix elements $|Y_r-Y_s|\le10\log N+1$. The [magnetic transfer bound](magnetic_spectral_window.md) retains norm at least $c\sqrt{V/\beta}$ there after removing the reverse tail by thermal adjointness. The electric graph estimate bounds its norm by $CV(1+V+10\log N)^2\le C'V^3$, so the electric contamination is at most $C N^{3/2}/\beta$, smaller by a factor tending to zero. Restoring the original two thermal powers costs no more than $\exp[-N(10\log N+1)]$ in this case, below either stated Gram cost. This proves all four leading logarithmic lower bounds uniformly over the corresponding real mass intervals and all complex source directions as stated.

**Signed review.** The rectangular comparison, repeated-link moment, and all four rate constants pass. The proof concerns the propagated electric–magnetic Gram matrix. The physical Ward tuning determinant involves separate signed contractions.
