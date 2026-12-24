# Integrating the third coefficient in the original link variables

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14.1 at C18 and D01. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [the local third coefficient (3)–(4)](overlap_thermal_density_cubic_dec24.md)
at **90f35d4d28282c9f8337f424493c45d385eba6d0**. Keep both
[frames and the scale decomposition (1)–(6)](overlap_thermal_density_frames_dec24.md)
there. The interval is $\beta^{6/25}/3\le H\le\beta^{2/5}$,
$q=\ell^{10}/\sqrt\beta$, $\beta^{1/5}/2<r\le\beta^{1/5}$.
All statements are local on the open set of passing rectangles.

## 1. A second velocity

Use the real Euclidean product on links. For each dyadic
$1\le h<r$ define $R_h$ by its pairing with any link array $Z$,
$$
 \begin{aligned}
 \langle Z,R_h\rangle
   &=\mathcal C(Z,X^{(h)},X^{(h)})
        +\mathcal C(X^{(2h)},Z,X^{(h)})
        +\mathcal C(X^{(2h)},X^{(2h)},Z).
 \end{aligned}                                                       \tag{1}
$$
The fixed-slot absolute sums in the third coefficient give
$\|R_h\|_\infty\le C\ell^C q^2/h$ and its support is in
$[1/16,15/16]^4$ in cube units. Since
$X^{(h)}-X^{(2h)}=K_h B^* B X$ and $K_h$ is real self-adjoint,
$$
 \begin{aligned}
 &\mathcal C(X^{(1)},X^{(1)},X^{(1)})
                    -\mathcal C(X^{(r)},X^{(r)},X^{(r)})\\
 &\hspace{10mm}=\sum_{\substack{1\le h<r\\\rm dyadic\ scales}}
                       \langle B^* B X,K_h R_h\rangle ,\\
 &|\mathcal C(X^{(r)},X^{(r)},X^{(r)})|
                         \le C H^4\ell^C q^3 r^{-3/2}.
 \end{aligned}                                                       \tag{2}
$$
The last line uses the straight-segment gain on all three slots.

Take a scalar cutoff $\chi_2$ equal to one on
$[1/20,19/20]^4$, zero outside $(1/32,31/32)^4$ and between
zero and one. Put
$$
 Z_2=\chi_2\sum_{\substack{1\le h<r\\\rm dyadic\ scales}}K_h R_h,
 \qquad (\mathcal V_2 U)_e=g_x (Z_2)_e g_x^{-1}U_e,\quad e=(x,y).
$$
Here the velocity uses **the first frame** $g$. It vanishes
off internal bonds. By frames (4) the maximum is at most
$C\ell^C r q^2$ since $K_h$ has counting one-norm at most
$C h^2$. Multiplication by $\chi_2$ changes (2) by at most
$C_L H^4\beta^{-L}$ for every fixed $L>0$, by the tails
beyond $cH$ there. Only $C H^4$ links support $B^* B X$.
In the first frame the original plaquette derivative therefore
satisfies
$$
 \left|\mathcal V_2 E_{\rm tot}
                 -\mathcal C(X^{(1)},X^{(1)},X^{(1)})\right|
             \le C H^4\ell^C\left(r q^4+q^3 r^{-3/2}\right).       \tag{3}
$$
Indeed the derivative of the deficit differs from the curl
pairing by at most $C q^2\|Z_2\|_\infty$ per face, by expansion
at identity with the axes fixed. This applies also on the
edge of the cutoff since the shifted faces are still internal.

## 2. Haar divergence of the second velocity

The unweighted bound is
$$
              |\operatorname{div}\mathcal V_2|
                     \le C H^4\ell^C q^2(\sqrt H+r).                \tag{4}
$$
Fix $e$ on this second support. Use the three axes in the
first frame at $x$ as in frames §1, testing along
$g_x v g_x^{-1}$ for each imaginary quaternion unit $v$.
In the following derivative estimates $\|\cdot\|_2$ denotes
the unnormalized Euclidean norm over links and colors.
By frames (3), $\dot X$ is a scalar array times $v$ plus
an error of two-norm at most $Cq\sqrt H$.
The maps $X\mapsto X^{(h)}$ have two-norm at most $C$
by their symbols, since $B^* B$ has operator norm at most
the symbol of $\Delta$ at each momentum. They act separately
and identically in each color. Thus the same decomposition
holds for $\dot X^{(h)}$ at all scales.

Consider the component of $\dot R_h$ parallel to $v$ at
each output link. The scalar array times $v$ in either
differentiated slot makes zero contribution, by the
antisymmetry in color at fixed links proved in the third
coefficient §3. With the other input held fixed, the
absolute row **and** column sums of the induced linear map
are at most $C\ell^C q/\sqrt h$, from the corresponding
fixed slots of $\mathcal C$. Its operator norm on counting
two-norms is bounded by the same quantity by weighted
Cauchy–Schwarz. Consequently
$$
 \|\langle v,\dot R_h\rangle_{\rm color}\|_2
                    \le C\ell^C q^2\sqrt H/\sqrt h .
$$
The kernel of $K_h$ has counting two-norm at most $C$,
so evaluation at $e$ after convolution costs at most this
last bound times $C$. The dyadic sum of $1/\sqrt h$ is
bounded. For the conjugation derivative use frames (2).
The scalar part gives $\langle v,[v,(Z_2)_e]\rangle=0$,
and the other part costs at most
$C\ell^C q\sqrt H\,r q^2\le C\ell^C q^2\sqrt H$.
Sum over the three unit axes and the internal links.
This proves (4) without the counting one-norm loss $h^2$
on the derivative.

## 3. Local bounds at both heights

Take $\mathcal V_\phi(t)=\mathcal V_1+\mathcal V_2$ with
the first term from the third coefficient and form
$$
 \widehat{\mathcal V}_\phi(t)=
     2\mathcal V_\phi(t)-\mathcal V_\phi(\sqrt2\,t),\qquad
 \widehat a_N(m,t)=2a_N(m,t)-a_N(m,\sqrt2\,t)
$$
at $t=\ell^2/H$. Let $w$ be the original
[smooth face collar](gauge_weight.md), and
$\widehat W_\phi$ the [height combination (3)](overlap_thermal_density_masks_dec24.md).
Then
$$
 \boxed{\begin{aligned}
 \|\widehat{\mathcal V}_\phi(t)\|_\infty
     &\le C\ell^C q,\\
 \left|\widehat W_\phi(t)-\widehat{\mathcal V}_\phi(t) E_{\rm tot}\right|
     &\le C H^4\ell^C\left(\beta^{-9/5}+\beta^{-1}H^{-2}\right),\\
 \frac1\beta
 \left|\operatorname{div}\widehat{\mathcal V}_\phi(t)
                     -\widehat a_N(m,t) S_\phi\right|
     &\le C H^4\ell^C\beta^{-9/5},\\
 \frac1\beta\left|\widehat{\mathcal V}_\phi(t)
                   \log\prod_{f\ {\rm faces}}w(U_f)\right|
     &\le C H^4\ell^C\beta^{-2}.
 \end{aligned}}                                                       \tag{5}
$$
Indeed the powers without log factors in (3) are
$-2+1/5=-9/5$ and $-3/2-3/10=-9/5$.
For (4) and the first velocity the divided error has power
at most $-2+1/5$ as both $\sqrt H$ and $r$ are at most
$\beta^{1/5}$. This proves the first three bounds by the
third coefficient (3). The collar is smooth, inversion
invariant and positive near one. Its log derivative vanishes
at one, hence costs $C q$ on every incident face since
the unit plaquette chord is at most $3q$. All such faces
are internal. This gives the last bound on positive weight.

The only cost in (5) that can increase per site above
$C\ell^C\beta^{-9/5}$ is the localization error
$C\ell^C/(\beta H^2)$. At the largest $H$ it has the same
power. Smaller cubes will be used only inside selected
regions.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
