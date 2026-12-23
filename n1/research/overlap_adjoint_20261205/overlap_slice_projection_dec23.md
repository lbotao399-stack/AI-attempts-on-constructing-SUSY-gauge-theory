# Uniform projection of the local frame, including zero modes

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14, C18, D01 and D02. Li Botao, operator.
OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Use [the four local fields](overlap_slice_target_dec23.md)
and [open estimates (1)–(4)](overlap_slice_gaussian_dec23.md)
through **b4c6b23a6933adc0ffba51caefe693bdcc4cbe58**.
Write $\delta=\beta^{-1/60}$, $L=\lfloor\beta^{1/12}\rfloor$
and $t=\beta^{-1/10}$. Supremums below are simultaneous
on the specified physical tile, independent of the
ambient period $N$.

## 1. The original probability and a source weight

Write $\mathcal B$ for the failure of any open estimate (1)–(2).
With the pure open law and the physical vacuum law as indicated,
$$
 \begin{aligned}
 \mathbb P_{{\rm g},{\rm box}}(\mathcal B)
                      &\le e^{-c n^4\delta^4},\\
 \mathbb P_m(\mathcal B)&\le C a^{1/3}\beta^2
                              \quad(0\le m\le1).
 \end{aligned}                                                       \tag{1}
$$
Indeed the second moment in [boxes (4)](overlap_massless_boxes_dec23.md)
costs $\exp(C n^4 s)$ with $s=(1+\log\beta)^{33}\beta^{-3/2}
=o(\delta^4)$. Thus the open comparison probability at
$\max(m,e^{-n^{1/3}})$ obeys the first bound with decreased
$c$ by Cauchy–Schwarz. Use boxes (5) and the two-event
relative entropy inequality to obtain
$$
   \mathbb P_m(\mathcal B)\le
       \frac{C n^4(1+\log n)n^{-1/3}+\log2}{c n^4\delta^4}.
$$
Since $an$ is fixed and $\log n\le C\beta$, this gives (1).

On the smaller domain $aN\le\beta^{1/3}$ we have also
$$
 \boxed{\displaystyle
        Z_0^{-1}\int_{\mathcal B}p_{\beta^{-1}}\,d\mu_\beta
                          \le e^{-c n^4\delta^4}.}                   \tag{2}
$$
Indeed the pure density bound relative to independent open
tiles and crossing Haar costs $\exp(CV(1+\beta)/n)$
by boxes §1 with no fermion trace. Now $V=N^4$ obeys
$V/n^4\le C\beta^{4/3}$. Both this log cost and $CVs$
are $o(n^4\delta^4)$, since $4/3-3/2=-1/6<-1/15$.
Apply boxes (4) for the second moment on the full torus
at $\beta^{-1}$ and for the partition ratio to zero.
This proves (2) even on fields with $p_0=0$.

## 2. Almost constant low columns in each good box

For every field off $\mathcal B$ and every allowed
$v(x)=a^2 h_x^T f(ax)$, with $h_x$ in the site's original
frame, we have
$$
 \boxed{\displaystyle
       \|v\|_2\le C,\qquad \|\Pi_t v\|_2\le C\delta .}                \tag{3}
$$
On every supported field the first norm is at most $C\sqrt\beta$.
In particular the dependence of a frame on arbitrarily small
plaquette vectors is allowed. The norm bound off $\mathcal B$
uses (2) of the open estimates and $|X_x|^2\le2\beta E_f$
for the fourth covector.

Take any unit $\psi=\Pi_t\psi$ on the full torus. Use
$W(x)$, the local maximum of adjoint plaquette chords times
thirty, and the form bound of [localized counting (3)](plaquette_low_mode_count.md),
blob **eabdc56e95619b72c8ac73711bea90fe9a2a365f**.
Put $r=\lceil1/t\rceil$. With $\chi$ the minimum of one and
distance to $\{W>t^2\}$ divided by $r$, set $w=\chi\psi$.
Use one if the set is empty. By the binomial commutator
estimate of [thermal projection §2](overlap_thermal_rows_projection_dec23.md),
blob **f9e3b8cf1139df9e3271854de6166fed85549e6b**,
$$
 \|Dw\|_2\le t+C/r,\qquad
 \tfrac12\sum_{\nu\ {\rm axes}}\|(1-T_\nu)w\|_2^2
                \le14\|Dw\|_2^2+\langle w,Ww\rangle\le C t^2 .
$$
The discarded sites on the compact support number at most
$C r^4 n^4/(\beta t^4)$, since the $r+10$ collar is internal
to the tile and the sum of the local squared maxima there
is at most $C n^4/\beta$. This count costs at most
$C r^2/(\sqrt\beta\, t^2)\le C\beta^{-1/10}$ in row norm
for bounded covectors. Discard also all bad boxes and sites
outside $I_Q$. Their total row norm is at most $C\delta$
by open (1)–(2), including the fourth covector. For that
covector on the good interiors use the positive excess
estimate of open (1) and charge at most $C\sqrt\ell$ per
remaining discarded site before multiplying by $a^2$.
The extra cost $C\sqrt\ell\,\beta^{-1/10}$ is at most
$C\delta$. Hence $\langle\psi,v\rangle$ differs from the
pairing of $w$ with the row restricted to the good interiors
by at most $C\delta$.

In each good tree frame every unit spatial or temporal
adjoint link differs from identity by at most
$C L^{5/2}/\sqrt\beta$ by open (3). The spin seam is
outside. Thus replacing internal covariant by ordinary
differences in the displayed sum costs at most
$C L^5/\beta$ in the squared estimate, using $\|w\|\le1$.
For each box replace $w$ by its ordinary average over
**all** its sites in that frame. The combined counting
norm of the error on good boxes is at most
$$
        C L(t+L^{5/2}/\sqrt\beta)\le C\beta^{-1/60}.                 \tag{4}
$$
Indeed in one interval the mean-square deviation is the
sum of squared pair differences divided by twice its length
for the unnormalized site sum. Telescope each difference
and use Cauchy–Schwarz, giving at most the squared length
times the sum of squared nearest-neighbor differences.
Tensorize by the four commuting coordinate averages,
each an orthogonal projection. This proves (4) on all
spin and adjoint components.

To pair with the resulting box constants it suffices to
project the restricted $v$ onto the same constants.
Freeze $f$ at one site per box at cost $CaL$ in its
row norm. By the second line of open (1) the squared norm
of the projected frozen row is at most
$C a^4 n^4\delta^2$. All bounds survive conjugating the
input or acting by a constant spin unitary. This proves
(3) by taking the supremum over $\psi$, with no spectral
assumption outside the physical tile.

## 3. The mixed entry at the same site

Number the four covectors in the order of the target.
For any two labels put $G_{ij}$ equal to the corresponding
entry of
$$
             G=\begin{pmatrix}
             1&0&0&2/\sqrt\pi\\
             0&1&0&0\\
             0&0&1&0\\
             2/\sqrt\pi&0&0&3/2
             \end{pmatrix}.
$$
Off $\mathcal B$, almost everywhere with respect to the
original gauge measure, for unit bounded Lipschitz
profiles $b$ supported as in the target,
$$
 \boxed{\displaystyle
  \left|a^4\sum_{x\ {\rm sites}}
               b(ax)\,h_{i,x}\cdot h_{j,x}
                  - G_{ij}\int b(X)\,d^4X\right|\le C\delta.}       \tag{5}
$$
The first three rows are orthonormal exactly. The first
scaled vector lies along the first row. Its mixed entries
therefore require only its length and squared length.
Discard the bad boxes and omitted sites at cost $C\delta^2$
in the sum and the same cost for the corresponding constant
means, by open (1)–(2) and $L^{-1}\le C\delta^2$.
Freeze $b$ on the remaining boxes, paying $CaL$ by the
total energy bound, apply the last line of open (1), then
undo freezing. Quadrature costs $Ca$. This proves (5).
In particular the shared color measurements have not been
replaced by two independent rotations.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
