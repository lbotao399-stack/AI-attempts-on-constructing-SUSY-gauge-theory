# A common shrinking energy region for the physical Wilson mass fit

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270).
Wilson–Majorana B08.3.3, B08.3.5, C14 and C18.
Li Botao, operator. OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Use [the threshold test](wilson_marked_paths_threshold_target_dec23.md)
and [the two independent copies (1)–(5)](wilson_marked_paths_columns_dec23.md)
through **ee174b11a26deae6013329ffc5d32085e8ecb015**.
In particular $3\mid N$, $t=N/3$, $\beta=4\log N$ and the
original mass $m$ ranges over the whole cap $|m|\le 1/2592$.
Here $W$ is the physical Wronskian. Use the full adjoint
two-weight measures and the original centered difference,
including all four spin outputs via the reflected half.

## 1. A uniform two-sided exponential estimate

Write $E_*=|\log(1+m)|$ and
$\|z\|^2=|z_0|^2+|z_1|^2+|z_2|^2$. For every $\eta>0$,
uniformly on the cap and all sufficiently large required $N$,
$$
 \boxed{\displaystyle
    c_\eta e^{-2t(E_*+\eta)}\|z\|^2
       \le\|\Phi(z)\|_2^2
       \le C_\eta e^{-2t(E_*-\eta)}\|z\|^2 .}                       \tag{1}
$$
In particular even the *least* eigenvalue of this actual Gram
matrix has the rate of the Wronskian. This concerns the full
matrix of (1) in the column proof, with its continuous diagonal
convention.

For the lower bound use the interval $I=[d,E_*+\eta]$ of
[Wronskian (4)](wilson_wronskian_rate_dec13.md), with fixed
$d>0$ chosen for this $\eta$. Use $E\in I$ and now **only**
$E'\in-I$. The first measure gives the uniform two-component
lower bound of columns §2. The second has positive mass
bounded below there. Its scalar Gram on the rows $(1,y)$,
$y=\sinh E'$, is bounded below uniformly too. In detail, by
[the signed comparison (5)](wilson_signed_clock_window_dec13.md),
blob **9030e5641ac07037b2de7a89f35966ad3793747a**, the
two-weight measures converge along any convergent mass
subsequence to the corresponding reference measures. Both
spin outputs are included by finite addition. The reference
has no atoms, so restrictions to the moving intervals converge
weakly, including their first two moments in $y$ on this common
compact range. A failing lower bound would give a limiting
unit scalar pair whose affine function vanishes almost everywhere
on a nonatomic positive measure. A nonzero affine function
has at most one zero, which is impossible. This replaces the
two opposite test intervals used for the coarser bound there.

On this rectangle $K=f_t(E)f_t(-E')
(1-e^{-(N-2t)(E-E')})$. Hence $h^2\ge c_\eta N
e^{-2t(E_*+\eta)}$ since $E-E'\ge2d$ and $x-y$ is bounded
above. Apply the calculation with $A+yB_1$ of columns §2.
It proves the first inequality of (1).

For the upper bound write $\nu=\mu+\mu_{\rm E}$ for the sum
of the full and electric diagonal measures in the indicated
half, and let
$$
    F(v)=\int [f_v(E)+f_v(-E)]\,d\nu(E).
$$
These are sums of original positive sheet forms. By
[threshold (2)–(3)](wilson_current_threshold_dec12.md)
and reflection, for any closed subinterval of $(0,1/2)$,
uniformly for $v/N$ there,
$$
                \log F(v)=-vE_*+o(N).                             \tag{2}
$$
For real clocks use log convexity between the adjacent integers
for the upper bound and the positive interval in Wronskian (4)
for the lower bound. The constants for the compact ratio
interval are uniform.

Let $\mathcal R$ be a Borel set of energy pairs and let
$\Phi_{\mathcal R}$ retain the indicated entries. By
$K/(x-y)\le (N/6)[f_t(E)f_t(-E')+f_t(-E)f_t(E')]$
as in [Gram (2)](wilson_ward_gram_dec14.md), also at equality
by continuation, one has
$$
 \begin{aligned}
 \|\Phi_{\mathcal R}(z)\|_2^2
  &\le C N^4\|z\|^2
     \sum_{\sigma=\pm1\ {\rm orientations}}\;
     \iint_{\mathcal R}
       e^{2|E|+2|E'|} f_t(\sigma E) f_t(-\sigma E')\,
                                        d\nu(E)d\nu(E').
 \end{aligned}                                                       \tag{3}
$$
Use the squared entry bound for the three terms of columns (1)
before summing. For either argument $e^{2|E|} f_t(E)$ is at
most $f_{t-2}(E)+f_{t+2}(E)$. Apply (2) and absorb the
polynomial factor in the exponential slack. This proves (1).

## 2. Simultaneous truncation, including merging thresholds

For $w>0$ retain the union
$$
 \mathcal R_w=\bigcup_{\sigma=\pm1\ {\rm orientations}}
       \{\,|\sigma E-E_*|\le w,\quad |-\sigma E'-E_*|\le w\,\}.
$$
Use the union once even where the two rectangles overlap.
To specify a uniform width define the following nonnegative
finite quantities on each sufficiently large required cutoff,
with $v_0=N/24$:
$$
 \begin{aligned}
 r_N&=\sup_{\substack{m\ {\rm in\ cap}\\
             v=t+j+l v_0,\ j\in\{-2,2\},\ l\in\{-1,0,1\}}}
                       |\log F(v)+vE_*|,\\
 b_N&=\sup_{\substack{m\ {\rm in\ cap}\\\|z\|=1}}
                      |\log\|\Phi(z)\|_2^2+2tE_*|,\\
 w_N&=\frac{240}{N}\big(r_N+b_N+(1+\log N)^2\big).
 \end{aligned}
$$
Here the finite $v$ list uses real spectral interpolation.
Equations (1)–(2) prove $w_N\to0$. This definition is an
analytic width, without an asserted numerical rate at finite $N$.
For $w\ge w_N$ one has
$$
 \boxed{\displaystyle
 \|\Phi_{\mathcal R_w^c}(z)\|_2^2
   \le e^{-Nw/48}\,\|\Phi(z)\|_2^2.}                               \tag{4}
$$
Indeed in each orientation of (3) at least one of its two
variables is outside its assigned interval. After using
$t\pm2$ as above, on $\sigma E-E_*>w$ bound the first factor
$f_v(\sigma E)$ by
$e^{-v_0(w+E_*)} f_{v-v_0}(\sigma E)$.
On $\sigma E-E_*<-w$ use
$e^{-v_0(w-E_*)} f_{v+v_0}(\sigma E)$.
Apply the same bounds on the second variable with the opposite
orientation. Integrating by (2), the extra shift in $E_*$
cancels in either case. The two bounded shifts of at most two
cost a fixed constant since $E_*$ is bounded. Hence
$$
   \|\Phi_{\mathcal R_w^c}(z)\|_2^2
     \le C N^4 e^{-2tE_*-Nw/24+2r_N}\|z\|^2 .
$$
Division by (1) in the units of $b_N$ proves (4).
No assumption on the separation $2E_*$ entered this argument.

## 3. The two independent readings after normalization

Let $G$ here denote the real Gram matrix
$G_{ij}=\operatorname{Re}\langle\Phi_i,\Phi_j\rangle_2$ of
the three indicated columns. Write $G(w)$ for the matrix with
both arguments restricted to $\mathcal R_w$. Thus $G_{00}=NW/g^4$,
$G_{01}=N\widehat\delta/(Z_N^2g^4)$,
$G_{02}=N^2 P/(Z_N^2g^4)$. No shift is made to the vacuum,
the two independent state sums or the coupling. The restriction
is a common orthogonal projection on the entries, so (4) gives
$$
             0\le G-G(w)\le e^{-Nw/48}G
$$
as real quadratic forms. For $i=1,2$ put
$u_i=G_{0i}/G_{00}$ and $u_i(w)=G(w)_{0i}/G_{00}$ with the
**unrestricted** Wronskian. Then uniformly for $w\ge w_N$
and all sufficiently large cutoffs,
$$
 \boxed{\displaystyle
    |u_i-u_i(w)|\le e^{-Nw/96}.}                                    \tag{5}
$$
Indeed the omitted mixed product is bounded by
$e^{-Nw/48}\sqrt{G_{00}G_{ii}}$, and
$\sqrt{G_{ii}/G_{00}}\le e^{b_N}$. In particular the high
energy contribution in these units vanishes faster than any
inverse power of $N$ even when $W$ is exponentially small.

For $\varepsilon=e^{-Nw/96}$ the following is an absolute
test of the mass at any requested precision $\alpha>0$.
$$
 \begin{aligned}
  |u_1(w)|>\varepsilon,\quad
  |u_2(w)|+\varepsilon<\alpha(|u_1(w)|-\varepsilon)
   &\ \Longrightarrow\
     \widehat\delta\ne0,\quad N|P/\widehat\delta|<\alpha,\\
  \widehat\delta\ne0,\quad N|P/\widehat\delta|<\alpha
   &\ \Longrightarrow\
   |u_2(w)|<\alpha|u_1(w)|+(1+\alpha)\varepsilon .
 \end{aligned}                                                       \tag{6}
$$
In particular for any sequence of regular masses with
$\log^+(1/|u_1|)=o(N)$ one may use the still shrinking width
$$
    w=w_N+\frac{384}{N}\log^+(1/|u_1|).
$$
Then $u_1(w)$ is nonzero eventually and the absolute difference
between $N P/\widehat\delta$ and $u_2(w)/u_1(w)$ vanishes
faster than every inverse power. Indeed it is at most
$2\varepsilon(1/|u_1|+e^{b_N}/|u_1|^2)$ for large $N$ by
(5) and $|u_2|\le e^{b_N}$. At every regular mass the same
cost formula applies if $\varepsilon<|u_1|/2$, but the width
need no longer shrink.

For example an error of size $\varepsilon/2$ in the second
entry when the first equals $\varepsilon^2$ changes the
quotient by $1/(2\varepsilon)$. This demonstrates the residual
risk in (5), without imposing an extra denominator hypothesis
on B08.3.5. The remaining task is to find regular masses at
the actual coupling with the required residuals, or to handle
cancellation on smaller scales if necessary. No sign at the
negative endpoint, regular root or compatible trajectory has
been deduced.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
