# Can the one-step estimate be used at the next scale?

[Step 10](../formal/overlay/Paper/Step10.lean#L78) · [Step 13](../formal/overlay/Paper/Step13.lean#L105) · [November §§120–122](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/6ca21d98b4022263fd7f2a3de5b5913b8495ee02/continuum-yang-mills-theory.pdf#page=989)

The interval printed in Step 13 alone is too wide. At scale $s$,
$x_s$ is the pure-gauge prediction for $\beta_s=4/g_s^2$.
The [article](main.tex#L192-L198) calls the bound on the interaction
and large-field arrays $\delta_s$. The following are bounds on the
**same two arrays** in the same norm. The [single-input estimate](../formal/overlay/Paper/Step10.lean#L78)
takes a step from $s$ to $s-1$.

| Use | Allowed $\beta_s/x_s$ | Bound on the arrays |
|---|---|---|
| Consequence stated in Step 13 | $[1/2,2]$ | $\delta_s$ |
| Take one step | $[53/100,7/4]$ | $3\delta_{s-1}$ |
| Compare two inputs | $[54/100,173/100]$ | $\delta_s/1000$ |
| Real part throughout the enlarged trial box | $[747/1000,1503/1000]$ | $\delta_s/1000$ on each component in the complexified bound |

The last row uses the actual choice of the initial arrays and the
one-step estimates. All statements here concern the sharp cutoff.
In particular, the [ratio-two change of variables](details.tex#L300)
for a different starting weight needs its own bounds.

## From one trial vector to the next

Use the notation of [(122.1)](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/6ca21d98b4022263fd7f2a3de5b5913b8495ee02/continuum-yang-mills-theory.pdf#page=989).
The trial vector $b$ has one inverse coupling per scale, from the
coarsest $0$ to the finest $k$. The increment $m_j$ is the sum of
the stationary gauge and fermion increments from $j+1$ to $j$.
Starting from $x$ at scale zero, the center and radius are

$$
c_s=x-\sum_{\substack{0\le j<s\\\text{block steps}}}m_j,\qquad
r_s=\frac{x_s}{(1+\log x_s)^{30}} .
$$

[The center estimate](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Vp929/Stage/Spine.lean#L54-L61)
uses the error for a whole interval of fermion increments once.
With $3x_s/4\le c_s\le3x_s/2$ and $r_s\le x_s/1000$,

$$
 |b_s-c_s|\le3r_s
 \quad\Longrightarrow\quad
 \frac{747}{1000}x_s\le\operatorname{Re} b_s\le\frac{1503}{1000}x_s,
 \qquad |\operatorname{Im} b_s|\le3r_s .
$$

At the [finest scale](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Vp929/Ladder/Bare.lean#L37-L48)
both arrays vanish for every trial coupling. At the next step,

$$
 0<\delta_{j+1}\le\delta_j,\qquad
 \delta_{j+1}/1000\le 3\delta_j.
$$

Thus (120.3) can be iterated downwards. In the
[recursion](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Vp929/Stage/Branch.lean#L51-L91),
the output arrays at $j$ and scalar correction $\Delta_j(b)$
depend only on entries above $j$. The scalar correction enters
the returned coupling with a minus sign. If $z$ is the shift of
the prescribed coupling at scale zero, the update has a plus sign,

$$
 \Phi_z(b)_s=c_s+z+\sum_{\substack{0\le j<s\\\text{block steps}}}\Delta_j(b).
$$

Subtract two consecutive fixed-point equations. This gives both
endpoints and every interior matching condition,

$$
 b_0=x+z,\qquad b_j=b_{j+1}+m_j-\Delta_j(b)
 \quad(0\le j<k).
$$

[The output identity](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Vp929/Stage/Real.lean#L55-L92)
uses this last equality, the recursion for the two arrays and the
recursion for the additive constant. [The delivered history](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Vp929/Fixed/Delivery.lean#L64-L86)
retains the same effective action, field normalization and correction
in the witness called **Exact**. Equality of partition functions alone
would not identify them.

## Check the two sums in (122.2)

Write $d_j=D(x_j)$ for the bound on $|\Delta_j|$ in (120.4).
The step $x_{j+1}-x_j=\ell$ is positive and constant. For
$Z(x)=1+\log x$, take $x$ large enough that $Z(x)\ge60$ and
$400d_j Z(x_{j+1})^{32}\le\ell$ at every scale. Such a choice uses
decay of $D$ against every power of $\log x$. The limit $D(x)\to0$
by itself would not suffice.

$$
\begin{aligned}
 \frac{400d_j}{r_{j+1}}
 &\le\frac{\ell}{x_{j+1}Z(x_{j+1})^2}
 \le\frac{\log(x_{j+1}/x_j)}{Z(x_j)Z(x_{j+1})}\\
 &=\frac1{Z(x_j)}-\frac1{Z(x_{j+1})},\\
 \frac{d}{dx}\frac{x}{Z(x)^{30}}
 &=Z(x)^{-30}\left(1-\frac{30}{Z(x)}\right),\\
 r_{j+1}-r_j&\ge \frac{\ell}{2Z(x_{j+1})^{30}}\ge4d_j .
\end{aligned}
$$

The log inequality follows by integrating $1/x$ from $x_j$ to
$x_{j+1}$. [Summation](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Vp929/Stage/Prices.lean#L66-L133)
gives, for $|z|\le r_0$,

$$
\sum_{\substack{0\le j<s\\\text{block steps}}}\frac{d_j}{r_{j+1}}\le\frac1{400},
\qquad
|\Phi_z(b)_s-c_s|\le |z|+\frac{r_s-r_0}{4}\le r_s.
$$

## Two checks of contraction

**Real inputs.** In (120.8) let $a$ bound the array difference
in units of $\delta_{j+1}$, and let $c$ bound the coupling difference
in units of $r_{j+1}$. The next array difference, now in units of
$\delta_j$, is at most $(a+c)/4$. The difference of the scalar
corrections is at most $100d_j(a+c)$. These are the two outputs
of the [comparison in Step 10](../formal/overlay/Paper/Step10.lean#L86).

For trials $b,b'$ let $B=\|b-b'\|_\infty$ be their greatest
coupling difference. The array difference starts at zero. Induct
from $k$ down to $0$,

$$
 a\le\frac B{3r_{j+1}},\qquad c=\frac B{r_{j+1}},
 \qquad\frac{a+c}4\le\frac B{3r_{j+1}}\le\frac B{3r_j}.
$$

Therefore

$$
\begin{aligned}
 \|\Phi_z(b)-\Phi_z(b')\|_\infty
 &\le\sum_{\substack{0\le j<k\\\text{block steps}}}
            |\Delta_j(b)-\Delta_j(b')|\\
 &\le\frac{400B}{3}
       \sum_{\substack{0\le j<k\\\text{block steps}}}\frac{d_j}{r_{j+1}}
 \le\frac B3 .
\end{aligned}
$$

[Lean](../formal/overlay/Paper/RealTuning.lean) proves existence,
uniqueness in this closed box and the error factor $3^{-n}$ after
$n$ iterations from any point of the box. It uses the real inequalities
above as hypotheses. For two solutions with different prescribed
values the sum of the absolute changes of their difference is at most
$B/3$. At every scale their difference in absolute value lies in
$[2B/3,B]$. A strict ordering at one scale persists at every scale.

**Holomorphic inputs.** The November argument gives a smaller
factor with the stronger input of holomorphy on the enlarged
box. On the segment between $b,b'$ with $B>0$, a displacement
along $b-b'$ with complex parameter of modulus $r_{j+1}/B$ changes
each coordinate $s>j$ by at most $r_{j+1}\le r_s$. Hence the
circle stays within $2r_s$ of the centers in the coordinates used
by $\Delta_j$. There is a further margin up to $3r_s$. Cauchy's
integral formula for the derivative along the line gives

$$
 |\Delta_j(b)-\Delta_j(b')|\le d_j B/r_{j+1},
 \qquad \|\Phi_z(b)-\Phi_z(b')\|_\infty\le B/400.
$$

For $B=0$ both sides vanish. The [November code](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Vp929/Analysis/Shooting.lean#L83-L138)
relaxes the factor to $1/4$ and uses $|z|<r_0/8$ for the holomorphic
solution. The argument for real inputs alone gives no holomorphic
extension in $z$.

The two arguments solve the finite coupling equations given the
one-step bounds. Neither argument establishes those bounds merely
from the gauge and fermion coefficients in Step 12. In particular,
[Step 14](main.tex#L258) also requires the integrated, normalized
source comparison between the two cutoffs.
