# Finite transfer sums for the signed Ward numerator and determinant

Issue 149, Wilson–Majorana B08.3. Li Botao, human operator. OpenAI Codex, calculation. Input `2a387d596c33e750cce7610616e3cf6594e933a8`. At spatial volume $V=N^3$, separation $t=N/3$, and $\beta=4\log N/K_0$ for one fixed $K_0>0$, retain the original unmarked partition $Z_N$ and current $c_2(t)$ in the normalization. For a physical transfer eigenvalue $\lambda_j>0$ write $x_j=\log(\|T\|_{\rm phys}/\lambda_j)$ for its excitation above the leading eigenstate. In **each** independent history, retain the transition between $r$ and $s$ when
$$
 |x_r-x_s|\le L\log N,\qquad
 \min(x_r,x_s)\le 61N^2/4.
$$
Keep both thermal arcs, equal eigenvalues on this set, all momentum multiplicities, the four spinor outputs, and the complete electric and magnetic matrix elements. Form the original two products using these restricted rows. Uniformly in the mass, the sum of the absolute errors in the numerator and determinant divided by $(Z_Nc_2)^2$ has logarithmic upper rate $-1$ at speed $N\log N$, for the following choices. [Original physical row formulas](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/68306a29bb3d471f80a9a26ea6eef71748582087/n1/research/cliff40_20261126/15/b08_bv_longitudinal_20261130/spectral/complete_longitudinal_spectral_covariance.md)

| Mass interval | $L$ |
|---|---:|
| $-1/2592\le m\le1/2592$ | 84 |
| $\max(-1/2592,-3g_N^2/25)\le m\le1/2592$, $g_N^2=4/\beta$ | 30 |

For separation $u=t,t\pm1$, the folded positive transfer sum at $\epsilon N$, $0<\epsilon<1/3$, absorbs the factor $e^{(u-\epsilon N)|x_r-x_s|}$ up to a factor two. The complete current and magnetic norms there are polynomial in $N$. Each signed row's absolute high-gap tail has logarithmic upper rate $-L/3$. Putting the squared derivative on the complete-current factor bounds each full or retained mixed row by a polynomial times $\sqrt{c_2(t)}$. Telescoping the two independent products and dividing by the physical normalization gives upper rate $3R/2-L/3$, with $R=18$ on the cap and $R=6$ on the forest interval from the current floor. The same method gives the possible negative part of the complete electric derivative row a uniform upper bound $C/(N\log N)$. [Two-arc argument, explicit magnetic bound and signed products](reviews/running_shifted_rows.md)

The second cutoff controls the number of retained states. The one-layer trace $Z_1$ gives, with the original one-link Wilson integral $\lambda_0(\beta)$,
$$
 \#\{j:x_j\le X\}\le e^X Z_1/\|T\|_{\rm phys}
 \le 5^{3/2}\lambda_0(\beta)^{-6}
       \exp\big[(3597/250)V+X\big].
$$
The first inequality sums $1\le e^{X-x_j}$ including all degeneracies. The second follows from the full canonical Fock trace, the empty-state Rayleigh trial and one tree-fixed two-slice integral. The underlying calculation gives a strict upper bound $3597/250$ on the volume coefficient. Every retained state satisfies $X=61N^2/4+L\log N$. [Trace determinant, trial and exact constant check](reviews/finite_physical_spectrum_scope.md)

On the discarded pairs with both excitations greater than $H=61N^2/4$, use the bounded complete vertex between the two inverse graph weights $(1+Y)^{-2}$, where $Y_j=\log(C_T/\lambda_j)$ and $C_T=e^{40V}\lambda_0^{3V}$. The two graph factors cost a polynomial times $e^{-(N-1)H}$ after assigning $u/N$ and $(N-u)/N$ of one transfer power to the two indices. The weighted arithmetic–geometric mean bounds this last product by $(u/N)e^{-x_r}+(1-u/N)e^{-x_s}$. Squared row and column sums cost the same operator norm squared. Summing leaves $Z_1/\|T\|_{\rm phys}$. The extra error has upper rate
$$
 \frac{3597}{250}-\frac{61}{4}=-\frac{431}{500}
$$
at speed $N^3$ after division by $(Z_Nc_2)^2$. This proves the stated finite-sum reduction. The signs and a strict determinant margin in these finite sums are open. [Independent scope review and replay](reviews/finite_physical_spectrum_scope.md)
