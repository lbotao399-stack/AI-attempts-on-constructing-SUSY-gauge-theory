# The cost of any appreciable low-mode mass on a small ball

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
task overlap-adjoint-20261205, D01.2 and XuGap U08–U09.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 29 December 2026 UTC.
[Input main](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/a2f5e495fa70bd728daa44368b9b78a4747fb44e).

## 1. A uniform spectral projection estimate

Use [Faces](faces.md) on the actual admissible background.
Let $R\ge r\ge1$ be lattice radii such that the Euclidean ball
$B_{2R}(z)$ and its fixed-width neighborhood lift injectively.
Write
$$
      U(z,R;\kappa)=
          \sum_{\substack{p\ {\rm meeting}\ B_R(z)\\r_p\ge\kappa}} E_p .
$$
Meeting a ball can here mean having a vertex in it. For any
$\eta>0$ and fixed $A_0<\infty$ there are constants
$C<\infty,\alpha>0,\epsilon_0>0$, independent of period and field,
such that
$$
 \begin{aligned}
   &U(z,R;\kappa)\le 27/4-\eta,\qquad 0\le\kappa R^2\le\epsilon_0\\
   &\hspace{10mm}\Longrightarrow\quad
    \boxed{\displaystyle
      \|\mathbf1_{B_r(z)}\mathbf1_{[0,A_0/R]}(|D|)\|_{2\to2}
                         \le C(r/R)^\alpha .}
 \end{aligned}                                                       \tag{1}
$$
Empty intervals are harmless. The estimate includes the kernel and
all coherent combinations of heights and chiralities. It permits
the maximum curvature in $B_r$ to stay at the original cap, even
where the spinor is largest.

**Proof.** There are at most $C_0 R^4$ faces in the sum before
imposing the threshold. The full deficit there is thus at most
$27/4-\eta/2$ if $C_0\epsilon_0^2\le\eta$. Suppose no power
estimate holds. By trying $C=j,\alpha=1/j$ as $j\to\infty$,
one obtains a sequence with $K=R/r\to\infty$ and unit spectral
vectors for which the two-norm on $B_r$ is at least $K^{-o(1)}$.
Indeed failure requires $K^{1/j}>j$. The operator $|D|$ and the
spatial cutoff commute with chirality, so one can take each such
vector $v$ chiral by choosing the larger restriction ratio.
Write $\mu(l)=\|\mathbf1_{B_l}v\|_2$. Then
$$
       \log(1/\mu(r))=o(\log K),\qquad \|Dv\|_2\le A_0/R .
$$

Take disjoint logarithmic intervals $[m,8m]$ between $rK^{1/3}$
and $rK^{1/2}$, with consecutive starting radii in ratio 16.
There are at least $c\log K$ of them. The sum of the increments
$\log(\mu(8m)/\mu(m))$ is at most $\log(1/\mu(r))$.
Choose one with
$\mu(8m)/\mu(m)=1+o(1)$.
Cut off $v$ by $\chi$ equal to one up to $2m$, zero from $4m$
onwards and $C/m$-Lipschitz. For $w=\chi v/\|\chi v\|_2$,
$$
 m\|Dw\|_2\le
 \frac{m A_0}{R\mu(m)}
  +C\frac{(\mu(8m)^2-\mu(m)^2)^{1/2}}{\mu(m)}
  +\frac{C m e^{-cm}}{\mu(m)}
        =o(1).                                                       \tag{2}
$$
Indeed the commutator on inputs inside $m$ and beyond $8m$ uses
only the exponential tail of the original overlap. On the rest
use the first kernel moment. Both bounds follow from the
finite propagation expansion in
[Overlap §2](../mass_gap_d01_localized_overlap_energy_20261229/overlap.md).
The first and last terms tend to zero since
$m/R\le K^{-1/2}$ and $m\ge K^{1/3}$.

Choose a number $T\to\infty$ slowly enough that
$T m\|Dw\|_2=o(1)$, $T\le K^{1/4}$, and choose a side
$n=32\cdot3^j$ between $Tm$ and $3Tm$. In particular
$n=o(R)$, $n e^{-cm}=o(1)$ for each fixed $c>0$.
Between $10m$ and $m\sqrt T$ there are arbitrarily many
disjoint annuli $s\le|x-z|\le2s$, separated by gaps exceeding
two. By bounded total action, one has deficit $o(1)$ on all
faces meeting it. Then $s=o(n)$, the support of $w$ lies in
$B_{s/2}$ and all faces needed up to $3s$ lie in $B_R$.
Use a two-unit enlargement of the annuli in this selection
if meeting is defined by intersection with a closed square.
Equation (2) and the choice of $n$ contradict
[Extension (1)](extension.md). This proves (1).

## 2. Consequence on the selected physical interval

Use [Cores §1](../mass_gap_d01_localized_overlap_energy_20261229/cores.md)
with $y$ the original bare startup parameter, denoted by $x_N$ in
[Tilt §1](../mass_gap_d01_paired_cell_sampling_20261229/tilt.md),
$t=y^{-1/2}\exp((\log\log y)^2)$, fixed physical
period and $a=a_N$. Fix any $C_1>0$, and take
$$
    R\longrightarrow\infty,\qquad t R^2\longrightarrow0,
    \qquad 1\le r=o(R),\qquad c_0R\le A_0 .
$$
The last condition includes every fixed physical window $c_0=aB$.
If some unit vector in $|D|\le c_0$ has two-norm at least
$(r/R)^{o(1)}$ on $B_r(z)$, then
$$
                \liminf U(z,R;C_1t)\ \ge\ 27/4 .                    \tag{3}
$$
Indeed, otherwise a subsequence contradicts (1).
In particular any fixed positive mass fraction suffices. The test
does not require the mass outside the small ball to tend to zero.
For example if one had a positive fraction in a ball of radius
$r_N$ with $t r_N^2\to0$ and $c_0 r_N\to0$, one could enlarge $r_N$
by a slowly diverging factor to obtain a suitable $R$. The enlarged
ball must still lift, automatic on the stated physical interval.

In [Regions §4](../mass_gap_d01_localized_overlap_energy_20261229/regions.md)
take $\mathcal B_x$ to contain every face meeting $B_{2R}(x)$.
For **every** $x\in B_r(z)$ the sum over $\mathcal B_x$ then
contains the sum in (3). More generally, several such bounds add
for disjoint contributing face sets inside $\mathcal B_x$.
This gives no multiplicity factor for overlapping cores.
The next [application](windows.md) uses the threshold $C_1=64$.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
