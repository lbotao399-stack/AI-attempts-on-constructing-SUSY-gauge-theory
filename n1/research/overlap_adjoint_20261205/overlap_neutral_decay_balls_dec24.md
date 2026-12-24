# Convexity on the unfrozen links and the interaction of the signs

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C15 and C17. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [the restriction](overlap_neutral_decay_freeze_dec24.md)
and [changes (1)–(3)](overlap_neutral_decay_changes_dec24.md)
through **c46c6644dd46b335174b47d5e8aac5403a081fc1**.
The data of the restriction are fixed. The free variables
are the real logarithms in the remaining balls. Use $d=d_b$.

## 1. The hard Hessian at growing width

Let $B_C Y$ be the right-translated variation of all fine
plaquettes at $R_e$ along $\exp(t Y_e)R_e$, with $Y_e=0$
on the tree and solved links. Use the sphere norm on each
Lie algebra and the corresponding product norms. With
subscript $0$ for the fine faces not crossing two coarse
directions,
$$
  (768b^8)^{-1}1\le (B_C)_0^*(B_C)_0\le B_C^*B_C\le24\,1 .          \tag{1}
$$
Indeed differentiate each hard interchange word in
freeze §1 at $t=0$. Each reference plaquette in the word
is identity. The conjugator variations cancel and the
other conjugations and inversions preserve the norm.
The square of $|Y_e|$ is thus at most $(16b^2)^2$
times the sum of the squared output norms on the indicated
faces based in its own cell, allowing arbitrary repetitions.
There are fewer than $3b^4$ hard links per cell.
The upper bound uses four edges per face and six faces
per edge. This is valid for any prescribed coarse array.

For a choice $\sigma$ of alternatives, the potential
$V_\sigma$ in the first history, up to assignment-independent
constants, is
$$
 V_\sigma=\beta\sum_{p\ \mathrm{fine\ faces}} E_p
      -\sum_{p\ \mathrm{fine\ faces}}\log w(U_p)-\mathcal L
      -2\sum_{e\ \mathrm{remaining\ links}}\log(\sin|X_e|/|X_e|).
$$
Here $E_p=1-\operatorname{Tr}U_p/2$, $w$ is the original
collar, and $\mathcal L$ is the log Pfaffian in changes (1).
The second history uses $-\sigma$. Write $g$ as a subscript
for the remaining principal block. On doubled balls
$$
 \begin{aligned}
 \|\nabla^2 V_\sigma-\beta(B_C^*B_C)_{gg}\|
     &\le C(\beta\delta+b^{14}),\\
 \nabla^2 V_\sigma&\ge\beta(1536 b^8)^{-1}1.                       \tag{2}
 \end{aligned}
$$
For the Wilson deficit use
$E_p=\|1-U_p\|^2/2$ in quaternion coordinates. Each touched
face has chord at most $9\delta$ and the first variations
differ from their reference values by at most $C\delta$
by the product rule on four factors. The remaining term of
the Hessian contains $1-U_p$ times a bounded second variation.
The Haar and collar terms are smooth with bounded derivatives
on these links and faces, and all three contributions have
bounded fine incidence. For the logarithm use changes (1)
and at most $3b^4$ links per cell for the Schur sums.
Now $b^8\delta+b^{22}/\beta\to0$ by target (1).
This proves (2) also for every convex combination $V$
of these potentials.

For any one-Lipschitz cell function $f$, multiplication
of gradients at $e$ by $\exp(\alpha f(x(e)))$ changes
the Hessian under conjugation by at most $C\alpha\beta$
in norm for $0\le\alpha\le c_0$. Use the finite incidence
above and, for the log term, the row and column sums
with an extra factor $\alpha d e^{\alpha d}$.
At $\alpha=c_1/b^8$ take $c_1$ small enough to use half
the lower bound of (2). Consequently with single-link
Lipschitz constants $F_e,G_e$ on the balls,
$$
  |\operatorname{Cov}_V(F,G)|
    \le \frac{C b^8}{\beta}
      \sum_{\substack{e,f\\\mathrm{remaining\ links}}}
                  F_e e^{-c d(x(e),x(f))/b^8}G_f .                 \tag{3}
$$
This uses the [ball calculation §3](overlap_hard_correlations_good_dec24.md),
blob **0dbd9f220caf9771deadc2633b5cee0b0d0d8723**.
In detail, use the same radial cutoff outside the balls
and growing sum of fourth powers of distances to the balls.
Its eventual Hessian lower bound is half of (2) and the
additional diagonal blocks commute with the weight.
Take $c_1$ small enough once more. The conjugated derivative
flow is bounded by $e^{-c\beta t/b^8}$, giving (3) upon
integrating the gradient covariance formula and passing
to the restricted law. The same proof without weights
gives a variance constant $C b^8/\beta$ in the gradient
square norm. The extension threshold is allowed to depend
on the particular frozen field.

## 2. Sign weights and observables

Let $Z(\sigma)$ be the integral of $e^{-V_\sigma}$ in the
remaining real variables. Put
$W(\sigma)=\log Z(\sigma)+\log Z(-\sigma)$, so the exact
sign probability is proportional to $e^W$. For a test
$F$ suppose nonnegative deterministic cell weights $L_F$
bound the Lipschitz constant at each remaining link by
$L_F(x(e))$ and bound its change on a swap by
$\sum_{X\in I_i\ \mathrm{cells}}L_F(X)$. Write
$M_F(\sigma)=E_{V_\sigma} F_\sigma$ for its conditional
mean. Then
$$
 \begin{aligned}
 |\Delta_i\Delta_j W|
 &\le C\beta b^{16}
       \sum_{\substack{X\in I_i,\ Y\in I_j\\\mathrm{cells}}}
                     e^{-c d(X,Y)/b^8}\qquad(i\ne j),\\
 |\Delta_i M_F|
 &\le C b^{16}
       \sum_{\substack{X\ \mathrm{arbitrary},\ Y\in I_i\\
                  \mathrm{cells}}}
                      L_F(X)e^{-c d(X,Y)/b^8}.                    \tag{4}
 \end{aligned}
$$
In the second sum only $Y$ is restricted to $I_i$.

In fact a face cannot meet two frozen components.
Its derivative at a remaining link is uniformly bounded
after division by $\beta$. Thus (1) of changes gives the
mixed change of the potential with only the log Pfaffian
cost, and
$$
 |\nabla_e\Delta_i V|
       \le C\beta\sum_{X\in I_i\ \mathrm{cells}}e^{-c d(x(e),X)}.
$$
Interpolate the four potentials by the product weights of
two Bernoulli variables, writing $V$ for their weighted
average and $s,t$ for the two probabilities. Then
$$
 \partial_s\partial_t\log\int e^{-V}
    =-E_V\partial_s\partial_t V+
                 \operatorname{Cov}_V(\partial_s V,\partial_t V).
$$
Insert (3) and sum at most $3b^4$ links per cell at each
end. The two end kernels have fixed exponential rates,
so their sums after reserving a fraction of the middle
exponent cost only a constant. This proves the first line
of (4). Interpolate one potential and hold the first test
fixed, then add the direct change. The same calculation
gives the second line. This interpolation is in scalar
potentials on a common real domain. It does not require
invertibility along an interpolation of the gauge links.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
