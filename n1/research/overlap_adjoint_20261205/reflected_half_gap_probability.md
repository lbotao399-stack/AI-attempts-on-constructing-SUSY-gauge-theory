# A gap bound in probability for both reflected halves of the original source

Issue #305, adjoint overlap C14. Li Botao, operator. OpenAI Codex, calculation. The independent transfer reviewer also obtained the product-of-slice-gaps argument and the length bound on the tree paths. The independent index reviewer supplied the inverse-moment extension below. Let $U$ be drawn from the unrestricted original massless terminal-source law, or the ordinary massless vacuum law, on the same running trajectory as the [two-cut gauge estimate](sewn_gauge_surface_probability.md). For both self-sewn outputs $W_i(U,U)$ simultaneously, with probability at least $1-e^{-cN^4\log N}$ and for sufficiently large $N$,
$$
 s_{\min}(D(W_i(U,U)))\ge e^{-CN\log N},\qquad
 2^{-r/2}\le \frac{T_B(W_i(U,U))}{p_0(W_i(U,U))}
                 \le e^{C_rN\log N},\quad i=1,2.                       \tag{1}
$$
Here $r$ is the original fixed terminal rank, $T_B$ the physical top coefficient at blocking length $B=N/32$, and $p_0$ the ordinary massless Majorana Pfaffian. The probabilities refer to a single original input. Its two exact reflection doubles have dependent links.

### An inverse moment for the spatial Wilson Laplacian

For a time slice $t$, put $b_t=\min(1,\lambda_{\min}(B_t))$, with $B_t$ the spatial Wilson Laplacian sum in the [massless gap proof](reflected_half_massless_gap.md). Under bare product link Haar measure there is an absolute $c_0>0$ such that, for $y\ge0$,
$$
 \Pr\{b_t\le c_0N^{-4} e^{-y}\}\le e^{-2N^3 y}.                       \tag{2}
$$
To see this, let $z=c_0N^{-4} e^{-y}$. A real normalized adjoint color eigenvector for $B_t$ with eigenvalue at most $z$ has squared covariant edge differences summing to at most $2z$. Spin factors out. Fix a shortest-path spanning tree from one root; all tree paths between two vertices have length at most $3N$ on the spatial torus. Along any such path the deviation from parallel transport is at most $\sqrt{6Nz}$ by Cauchy–Schwarz and unitarity. At a largest site the vector norm is at least $N^{-3/2}$. At the fixed root it is therefore at least $N^{-3/2}/2$ for small enough $c_0$. Going out from the root, crossing any non-tree edge, and returning along the tree costs at most $C\sqrt{Nz}$ before normalization: each traversed edge occurs at most twice. Consequently every one of the $2N^3+1$ based non-tree holonomies moves the **same** unit root direction by at most $C N^2\sqrt z$ in Euclidean chord.

Given the tree links, all these holonomies are independent Haar rotations in the adjoint. For a specified direction the probability to move it by chord at most $h\le2$ is $h^2/4$, the area fraction of a spherical cap. Cover the unit sphere by at most $C h^{-2}$ balls of radius $h=C N^2\sqrt z$. If the eigenvector exists, a net direction is moved by at most $3h$ by every rotation. The union bound costs $C h^{-2}(9 h^2/4)^{2N^3+1}$. Decreasing $c_0$ absorbs all absolute factors in the power $2N^3$ and gives (2).

Under bare Haar the $N$ spatial slices use disjoint link variables. Put $X_t=\max(0,\log(c_0N^{-4}/b_t))$, defined almost surely by (2). Integrating its tail yields $\mathbb E e^{N^3 X_t}\le2$. Independence and Markov's inequality give
$$
 \Pr_{\rm Haar}\left\{\sum_{t\ {\rm time\ slices}} X_t>L\right\}
 \le 2^N e^{-N^3 L}.
$$
After stripping the common gauge maximum, both physical densities are at most one and both original partitions are at least $\exp[-C N^4(1+\log\beta)]$ by the [full-tree integral](electric_energy_small_deviations.md) and [top domination](terminal_spectral_probability.md). Multiplying the last bound by this reciprocal partition and taking $L=N\log N$ proves, since $\beta/\log N$ stays in a fixed compact positive interval, that outside physical probability $e^{-cN^4\log N}$,
$$
 \sum_{t\ {\rm time\ slices}}\log(1/b_t)
 \le N\log(N^4/c_0)+N\log N .                                          \tag{3}
$$

### Propagation on an actual doubled half

Use the boundary and propagation inequalities of the [half-line calculation](reflected_half_massless_gap.md) with the particular $b_t$ of each slice of a double. In its notation $b_0\|f_0\|^2\le3\epsilon$, while
$$
 \|f_{t+1}\|\le C N^8(1+b_{t+1}^{-1})\|f_t\|.
$$
Each spatial slice of the original history occurs at most twice in a given self double, with conjugation by the temporal gauge frame leaving its spectrum fixed. Its sum of $\log(1/b_t)$ is therefore at most twice the right side of (3), including the boundary slices. Iteration up to $N-1$ and $\|f\|^2\ge(1-\epsilon^2)/26$ give $\epsilon\ge e^{-C N\log N}$ in both outputs. At positive least singular value, the determinant lemma for the [complete source](sewn_massive_surface_bound.md) gives
$$
 T_B/p_0\le c_B^{r/2}(1+t_B/s_{\min}(D))^{r/2},
 \qquad c_B=(1-B^{-1})/2,\quad t_B=(Bc_B)^{-1}.
$$
The exact lower bound $2^{-r/2}$ is the [terminal positivity inequality](terminal_spectral_probability.md). This proves (1). A fixed bound for the original integrated source ratio still requires control of two independent sewn histories or a direct estimate in the original vacuum units.

### Integrated moments on the same two doubles

For $0<h\le c N^3$, both outputs simultaneously obey
$$
 \mathbb E\!\left[\max_{i=1,2}s_{\min}(D(W_i(U,U)))^{-h}\right]
 \le e^{C h N\log N}.                                                  \tag{4}
$$
The constants are independent of $h,N$. Indeed before restricting to the high-probability event, the boundary recurrence just proved gives, almost surely,
$$
 \max_{i=1,2}\log\frac1{s_{\min}(D(W_i(U,U)))}
 \le C N\log N + C'\sum_{t\ {\rm time\ slices}} X_t .
$$
Here the initial $b_0^{-1}$ occurs once and each original slice occurs at most twice in the product of squared propagation factors. Under either original normalized input law,
$$
 \mathbb E\exp\!\left(N^3\sum_{t\ {\rm time\ slices}}X_t\right)
 \le 2^N e^{C N^4(1+\log\beta)}.
$$
Taking the concave power $C'h/N^3\le1$ **after** normalization gives (4). The determinant lemma in (1) then bounds the expectation of the maximum of the two $(T_B/p_0)^h$ by $e^{C_r h N\log N}$ for $0<h\le c N^3/r$. This includes all exceptional histories up to the Haar-null set. These ratios are evaluated on the correlated doubles of one input.
