# Exact all-mode flat minimum and a physical obstruction to symmetric prediction

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, adjoint overlap C14 and C18. Human operator
Li Botao. OpenAI Codex GPT-6 /root, 22 December 2026 UTC.
Input main **0bdbb17b2f2852ab1e1d8b6226268bb7ba6fa6fe**.

## 1. Fixing a thermal curve before integration

Use the [full law and winding construction (1)–(7)](overlap_winding_law_dec22.md)
**a96a79bec703e8052f0f1974edd13fc41ab2b141**. This choice affects
only the measured angle. In particular $N=32b$, $b=3^i$, the
original positive single-Majorana top law has the same $T_b$ and
the same thermal Schur matrix $D_b$ as in
[terminal spectral probability](terminal_spectral_probability.md)
**30c9097aafdba4f849a8025f04bd95fdcdf19177**.
Put $s_b=(1+b^{-1})/2$, $A_b=s_bD_b$ and
$a_b=s_{\min}(A_b)\in[0,1]$. The equality
$s_b/c_b=1+2/(b-1)$ gives exactly the normalization of
[the holonomy certificate (1)](overlap_holonomy_variance_certificate_dec20.md)
**bd1de0f1e7b87239a9656b551de7146672ffb07a**.
All these quantities exist almost surely under $\mathbb P_b^{\rm top}$,
including when $a_b=0$.

Take the list in winding law §1 to include every nonnegative integer
power of $a_b$ and the indicator of $a_b<1/684$. Fix any sequence
of curves in the resulting probability-one set, of length
$N+O(\beta(1+\log\beta)^2)$ eventually. Write $\Theta_b$ for its
angle. Let $d\eta(\theta)=(1+\cos\theta)d\theta/\pi$ on $[0,\pi]$
and use $S_*=[\pi/3,2\pi/3]$ as in
[the safe arc (9)–(14)](overlap_terminal_safe_arc_optimization_dec21.md)
**9cba4c1af70959d45be07fa362d1070ba5dc36a0**. Then
$$
 \boxed{\displaystyle
   \mathbb P_b^{\rm top}\{\Theta_b\in S_*\}
       \longrightarrow \eta(S_*)=\tfrac13 .}                        \tag{1}
$$
Indeed the sines at the two endpoints agree. For every continuous
function $F$ of two arguments on $[0,1]\times[0,\pi]$,
$$
 \mathbb E_b^{\rm top}\big[\mathbf1_{S_*}(\Theta_b)F(a_b,\Theta_b)\big]
  =\mathbb E_b^{\rm top}\int_{S_*}F(a_b,\theta)\,d\eta(\theta)+o(1).
                                                                        \tag{2}
$$
Use polynomials in the first variable with continuous coefficients
in the second by uniform approximation, then step approximations
in the angle and the interval assertion of winding law. This
does not require a limit law for $a_b$. The assertion for the
specific indicator in the list times a continuous angle function
holds by the same step approximation.

## 2. The entire flat minimum

On the flat thermal reference with fundamental link eigenangles
$\pm(\pi-\theta)/(2N)$ and spatial links one, for all $b\ge3$,
$$
 \boxed{\displaystyle
 f_b(\theta)=s_{\min}(A_b^{\rm fl}(\theta))
    =\frac{s_b\sin(\theta/64)}
       {\sqrt{\cos^2(\theta/64)+s_b^2\sin^2(\theta/64)}}
           \qquad(0\le\theta\le\pi).}                              \tag{3}
$$
At zero this is the detected kernel of
[the exact thermal pole](terminal_thermal_holonomy.md)
**f6ade4c46b6536ec09147bed3d98b8c13bd29978**.
For $\theta>0$,
$$
 Y_b=\frac{2}{b+1}Q_b(D^{-1}-1)Q_b^T,\qquad
                   f_b=(1+\|Y_b\|^2)^{-1/2}.
$$
On every spatially constant coarse mode, spatial alias sums kill
the nonconstant spatial aliases. The exact temporal sum in the
thermal pole proof gives the norm $s_b^{-1}|\cot(bq/2)|$ for
combined fine momentum $q$. Among these modes the smallest
distance of $bq$ to $2\pi\mathbb Z$ is $\theta/32$, attained by
a charged mode, including the tie at $\pi$.

For any nonconstant spatial coarse mode, each fine alias has a
spatial component at distance at least $2\pi/N$ from $2\pi\mathbb Z$.
In the negative Wilson scalar region every component distance
is below $\pi/2$. Thus the estimate of
[the all-mode bound (3)–(4)](overlap_terminal_gap_sharpening_dec21.md)
**228061fcf7aaee338ee1a8958147522ec7fb38b6**, applied in that
spatial direction, gives $\|D^{-1}-1\|\le 2/\sin(2\pi/N)$ on
each such alias. Here
$(D^{-1}-1)^\dagger(D^{-1}-1)=(D^\dagger D)^{-1}-1$.
In the nonnegative scalar region $D^\dagger D\ge1/2$ suffices.
Because the links commute on this reference, the cell sum is a
Fourier alias map. Distinct coarse momenta have disjoint aliases
and compression by the coisometry does not increase the norm.
For $N\ge96$,
$$
       \frac2{\sin(2\pi/N)}
       \le \frac{100N}{99\pi}
       < b\,\frac{99}{100}\,\frac{64}{\pi}
       \le b\cot(\pi/64).
$$
Use $\sin x\ge x-x^3/6$, $\sin x\le x$ and
$\cos x\ge1-x^2/2$. Multiplication by $2/(b+1)$ proves strict
dominance by the spatially constant sector, hence (3).

In particular $f_b$ converges uniformly to $f$ given by (3) with
$s_b$ replaced by $1/2$. Differentiating at $x=\theta/64$ gives
$$
        f_b'(\theta)
       =\frac{s_b\cos x}{64(\cos^2x+s_b^2\sin^2x)^{3/2}}
       \ge\frac{99}{12800}>\frac1{130}.                             \tag{4}
$$
Both (2) and its version with the specified indicator therefore
apply to these varying continuous functions by uniform convergence.

## 3. An obstruction to the symmetric scalar test on these curves

By the Pythagoras identity in
[scalar prediction (5)–(7),(12)](overlap_terminal_scalar_prediction_dec22.md)
**a7203634e1bece0faa5228f1e4a699dfe0183734**, for every finer
conditioning of the selected holonomy the entire symmetric budget
$\mathcal S_{b,*}$ equals
$\mathbb E_b^{\rm top}[\mathbf1_{S_*}(\Theta_b)
                       |a_b-f_b(\Theta_b)|^2]$.
Equation (2) now implies
$$
 \begin{aligned}
 \liminf_{b\to\infty}\mathcal S_{b,*}
 &\ge \inf_{z\in[0,1]}\int_{S_*}|z-f(\theta)|^2\,d\eta(\theta)\\
 &\ge \frac1{2\pi}\frac{(\pi/3)^3}{12\cdot130^2}
   =\frac{\pi^2}{648\cdot130^2}
   >\frac1{1\,300\,000}>\frac1{750\cdot23104}.                      \tag{5}
 \end{aligned}
$$
The density on the interval is at least $1/(2\pi)$. For Lebesgue
measure on length $L$, the least integrated square error of a
constant is the double integral of the squared difference divided
by $2L$. Apply (4) to the two arguments and integrate
$|\theta-\theta'|^2$. This proves (5) even if $a_b$ is deterministic
or converges to one.

Thus the small symmetric budget in scalar prediction (12) cannot
hold eventually **for these windings**, even if the score term
were free. This does not disprove its conditional implication
or assert an obstruction for every other choice of holonomy.

## 4. The one-sided estimate with no Fisher hypothesis

Keep
$$
 V_{b,*}^{\rm top}=\mathbb E_b^{\rm top}\!\left[
    \mathbf1_{S_*}(\Theta_b)(f_b(\Theta_b)-a_b)_+^2\right],
 \qquad
 V_b^{\rm top}=\mathbb E_b^{\rm top}(f_b(\Theta_b)-a_b)_+^2,
$$
where the positive part is the maximum with zero. For $d=1/684$
use $a_b=s_b s_{\min}(D_b)$ with $s_b\le1$. By (2) for the
indicator in §1, and (4),
$$
 \begin{aligned}
 V_{b,*}^{\rm top}
  &\ge \mathbb P_b^{\rm top}\{a_b<d\}
              \int_{S_*}(\theta/130-d)_+^2\,d\eta(\theta)+o(1),\\
 V_b^{\rm top}
  &\ge \mathbb P_b^{\rm top}\{a_b<d\}
              \int_0^\pi(\theta/130-d)_+^2\,d\eta(\theta)+o(1).
 \end{aligned}
$$
The second line uses the same interval proof with the whole range.
On $S_*$ the integrand before squaring is positive, and
$$
 \int_{S_*}\theta\,d\eta(\theta)
      =\frac{\pi}{6}+\frac{\sqrt3}{6}-\frac1\pi
      >\frac{2179357}{4412250}.
$$
Use $\pi>333/106$ and $\sqrt3>1732/1000$. Hence by
Cauchy–Schwarz and $\eta(S_*)=1/3$
the first integral is at least
$$
        3\left(\frac{2179357}{4412250\cdot130}
                             -\frac d3\right)^2>\frac1{31000}.
$$
For the second, subtract from the full square at most
$(2/\pi)\int_0^{130d}(d-\theta/130)^2\,d\theta$. The result is
bounded below by
$$
      \frac{\pi^2/3-2}{130^2}
         -\frac{2d}{130}\left(\frac\pi2-\frac2\pi\right)
         +d^2-\frac{260 d^3}{3\pi}>\frac1{17500},                  \tag{6}
$$
using $333/106<\pi<355/113$.
Consequently the complete terminal-top probability satisfies
$$
 \boxed{\displaystyle
 \mathbb P_b^{\rm top}\{s_{\min}(D_b)\ge1/684\}
   \ge 1-\min(31000 V_{b,*}^{\rm top},17500 V_b^{\rm top})-o(1).}    \tag{7}
$$
This retains the full positive density at fine vacuum zeros.
The angle is only a probe. No sign, gauge weight, spin condition,
Schur matrix, coisometry, source normalization or contact has changed.

In particular if the upper limit of the minimum in (7) is less than
one then the [complete fixed-resolution criterion](terminal_normalization_equivalence.md)
holds. Indeed for any smaller positive lower probability $p$,
the spectral probability identity gives
$\int T_b\,d\mu_\beta/Z_0\le684^{r/2}/p$ eventually. We have proved
the angular input (1), the independence test (2) and the obstruction
(5) on these curves. The required upper bound on the **one-sided**
spectral displacement in (7) is still missing. The angular law alone
places no lower bound on the actual least singular value.
