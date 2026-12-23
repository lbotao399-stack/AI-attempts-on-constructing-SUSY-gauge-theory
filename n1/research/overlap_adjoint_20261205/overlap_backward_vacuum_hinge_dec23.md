# A sharp bounded backward weight for terminal vacuum normalization

Issue [#305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305). Task overlap-adjoint-20261205, adjoint overlap, scalar input to C14 and C18. Human operator Li Botao. OpenAI Codex GPT-6.2 Sol. Scientific input cce8f222dbae4a1c8b253d7bdafefe181b4515c6, 23 December 2026.

## The original vacuum as a lower bound from one backward evaluation

Use the original massless adjoint half overlap, antiperiodic temporal spin, periodic spatial spin, smooth gauge measure, and all rows, contacts and image multiplicities of the chosen terminal-top coefficient. The regulated operator is the half normalization of November's [WilsonFrame.overlap and gw](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Overlap.lean#L14-L64). Keep the original vacuum integral and the actual terminal law at \(t\) of [the December 16 prediction proof, §§3–4](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/cb7d6c68d83ecc5e92b9ce64de56eda02922084f/n1/research/overlap_adjoint_20261205/overlap_terminal_prediction_dec16.md).

For \(0<r<1\), evaluate the same physical terminal polynomial at \(t_r=r\rho/(1-r\rho)\), where \(\rho=t/(1+t)\). The gauge integral and physical probability law are kept fixed. Under the terminal-top law at \(t\), the contact-stripped backward weight is

$$
 V_r(U)=\frac{F_U(t_r)/(1+t_r)^n}{F_U(t)/(1+t)^n}
       =\prod_{j=1}^M [r^2+(1-r^2)g_j].
$$

This is the same-row determinant product of the December 16 proof. Each \(g_j\in[0,1]\) is a squared singular value of the actual terminal quadratic, counted once per quartet, including zero and unit quartets. The original massless vacuum likelihood relative to the undivided top coefficient in these units is \(\prod_jg_j\), by [#749](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/749). No conditioning on vacuum positivity is used.

For \(x,y\in[0,1]\) the two-factor identity is

$$
 r^2+(1-r^2)xy-[r^2+(1-r^2)x][r^2+(1-r^2)y]
 =r^2(1-r^2)(1-x)(1-y)\ge0 .
$$

Iterate it to conclude

$$
 \boxed{\quad
 0\le \frac{(V_r-r^2)_+}{1-r^2}
 \le \prod_jg_j\le\min_jg_j .
 \quad}                                                        \tag{1}
$$

Here \(s_+=\max(s,0)\). The lower envelope for the vacuum product in (1) is pointwise sharp given \(V_r\) and \(M\). For \(V_r\ge r^2\), retain one \(g_j=(V_r-r^2)/(1-r^2)\) and set all others to one. For \(r^{2M}\le V_r\le r^2\) and \(M>1\), take one zero quartet and set each remaining factor in \(V_r\) to \((V_r/r^2)^{1/(M-1)}\). These are spectral factor models. As any \(g_j\) tends to zero at thermal resonance, the limiting backward weight is at most \(r^2\) and the lower envelope tends to zero. Exact kernels and charged saturation remain in the top law.

The approximation from below has absolute error at most \(r^2\), independently of \(M\). Each factor of \(V_r\) is at least \(g_j\), so

$$
 0\le \prod_jg_j-\frac{(V_r-r^2)_+}{1-r^2}
 \le\prod_jg_j-\frac{(\prod_jg_j-r^2)_+}{1-r^2}\le r^2.
$$

The last bound is immediate if \(\prod_jg_j\le r^2\). Otherwise the last difference is \(r^2(1-\prod_jg_j)/(1-r^2)\le r^2\).

Let \(Y(t)=\mathcal Z(t)/[Z_0(1+t)^n]\), where \(\mathcal Z(t)\) is the full integral of \(F_U(t)\). Taking expectation in the actual top law gives

$$
 \mathbb E_t\frac{(V_r-r^2)_+}{1-r^2}\ge\epsilon>0
 \quad\Longrightarrow\quad
 Y(t)\le\epsilon^{-1},\qquad
 \mathbb P_t\{\sigma_{\min}(\mathcal A_t)^2>\epsilon/2\}
      \ge\frac{\epsilon}{2-\epsilon}.                         \tag{2}
$$

For the probability, use \(0\le\min_jg_j\le1\) and split the expectation at \(\epsilon/2\). Conversely, if \(Y(t)\le C\), the absolute approximation gives a uniform margin \(1/(2C)\) in (2) for a fixed \(r\) with \(r^2\le(2C)^{-1}\).

The positive part matters. For \(r^2=1/2\), take unit response with top probability \(1/4\) and two saturated quartets with top probability \(3/4\). The mean backward weight is \(7/16\), below \(r^2\), whereas \(\mathbb E_t(V_r-r^2)_+/(1-r^2)=1/4\) and \(Y(t)=4\). Such a finite mixture is realized by nonnegative contact-stripped products with a constant and a fourth Cayley power. In particular, an estimate on the global linear backward contrast, or equivalently the corresponding forward ratio at the smaller strength, can fail while the bounded observable in (2) certifies normalization at the physical strength.

## Prediction with all discarded conditional means

Let \(\mathcal F\subseteq\mathcal G\) be two physical gauge conditioning algebras, \(J\) an \(\mathcal F\)-measurable event, and \(h\) a real-valued, square-integrable, \(\mathcal F\)-measurable predictor of \(V_r\). The one-power identity of [the forward cyclic mark proof, equation (15)](overlap_forward_cyclic_marks_dec22.md) applied with \(1_J\) gives

$$
 \begin{aligned}
 \mathbb E_t1_J|V_r-h|^2
   ={}&\mathbb E_t1_J\operatorname{Var}(V_r\mid\mathcal G)\\
      &+\mathbb E_t1_J|\mathbb E_t(V_r\mid\mathcal G)-\mathbb E_t(V_r\mid\mathcal F)|^2\\
      &+\mathbb E_t1_J|\mathbb E_t(V_r\mid\mathcal F)-h|^2 .
 \end{aligned}
$$

The middle term is the variance of the discarded conditional means. The positive part is one-Lipschitz, so the contribution of \(J\) to the numerator of (1) is bounded below by

$$
 \mathbb E_t[1_J(h-r^2)_+]
     -\sqrt{\mathbb P_t(J)\,\mathbb E_t1_J|V_r-h|^2}.          \tag{3}
$$

For example, if \(h\ge r^2+\nu\) on \(J\), \(\mathbb P_t(J)\ge p>0\) and the square root of the full prediction budget is at most \(\nu\sqrt{p}/2\), then (2) holds with \(\epsilon=p\nu/[2(1-r^2)]\). The inequality uses the complete physical law at \(t\) throughout and only asks for accuracy on the predictor's event. Under a source-preserving one- or two-loop estimate with fixed \(p,\nu\), a remainder bounded by \(C\beta^{-3/50}\) in that budget's square root suffices. If the error after factoring out the translated gain persists at fixed \(r\), its amplitude before the gain must grow at least as \(\beta^{3/50}\). The positive contribution in (3) still needs a bound in the actual interacting law. An extensive clipped-pressure estimate gives neither that prediction nor the probability of \(J\).

There is also a bound for a prediction error measured directly in original vacuum units. Write \(\alpha=\mathbb E_t[1_J(h-r^2)_+]>0\) and let \(\mathscr E=Y(t)\mathbb E_t1_J|V_r-h|^2\), the integral of the squared residual against \(1_JF_U(t)\,d\mu_\beta/[Z_0(1+t)^n]\). Multiply (3) by \(Y(t)\) and use (1) to obtain \(1-r^2\ge \alpha Y(t)-\sqrt{\mathbb P_t(J)\mathscr E Y(t)}\). The quadratic inequality in \(\sqrt{Y(t)}\) gives

$$
 Y(t)\le
 \left(\frac{\sqrt{\mathbb P_t(J)\mathscr E}+
     \sqrt{\mathbb P_t(J)\mathscr E+4\alpha(1-r^2)}}{2\alpha}\right)^2. \tag{4}
$$

A fixed positive lower bound on \(\alpha\) and a uniform finite bound on the original-vacuum error suffice. All three terms of the prediction decomposition are multiplied by \(Y(t)\) when estimating \(\mathscr E\).

The massless high-band estimates of [#783](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/783) treat selected ordinary pairings and leave the low ordinary integral and terminal saturation open. The present result gives the sharp clipped alternative to the linear ratio test of [#778](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/778) for the fixed-resolution scalar problem. The uniform interacting prediction estimate, the full hierarchy of fine-source insertions, the coupled trajectory and milestone credit require separate proofs.

Replay from the repository root:

    python3 -I -B n1/research/overlap_adjoint_20261205/check_overlap_backward_vacuum_hinge_dec23.py
