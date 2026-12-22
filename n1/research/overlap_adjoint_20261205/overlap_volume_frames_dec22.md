# A fourth-power estimate for both ends of the physical overlap strip

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, adjoint overlap C14 and C18 at D01 and D02.
Human operator Li Botao. OpenAI Codex GPT-6 /root, 22 December 2026 UTC.
Input main **f1d2229aea608c31401b9824261b5773cb3241a9**.

Use the full law, interval, norms, $\mathcal B,\mathcal T$ and
$u_0,\tau,d$ of [transmitted volume (1)–(7)](overlap_transmitted_volume_dec22.md).
For site multiplication $F$ by the coisometric color rows of
[reflected intervals (1)](overlap_sewing_bands_dec20.md)
write $F_{\rm end}$ for the corresponding boundary map. Both have
product with their adjoint equal to identity, act trivially on spin
and are repeated on the reflected legs. Subscript $\rm f$ means the
free operator on each copy, with the same spin signs. Include the
independent uniform translation used for the fourth moment in each
expectation. All matrix adjoints use the original counting and
spectral inner products.

For $f_\tau$ of transmitted volume (7) put $\ell=1+\log(1/\tau)$.
We prove
$$
 \boxed{\begin{aligned}
 &\mathbb E_\rho\|
  \mathcal T^\dagger f_\tau(\mathcal B)\mathcal T
    -F_{\rm end}\mathcal T_{\rm f}^\dagger
          f_\tau(\mathcal B_{\rm f})\mathcal T_{\rm f}
              F_{\rm end}^\dagger\|_{\rm HS}^2\\
 &\hspace{20mm}\le C A\ell(u_0^2+u_0^4/\tau^2)\le C A\tau^3 .
 \end{aligned}}                                                       \tag{1}
$$
The bound $C A u_0^2/\tau$ of [end frames §2](overlap_sewing_frames_dec20.md)
**b58ebc6ee4d57facd4bdf34bb86b5441a87f8d58** would cost
$C A\tau^{5/2}$ with these scales.

## 1. Fourth powers without a copy count

Let $L$ be a deterministic orthogonal direct sum of identical maps
$L_1$ into the single-copy site space. For a multiplication $M$
from the copy rows to the physical sites with
$\mathbb E_\rho\|M_x\|_{\rm HS}^4\le C u_0^4$ at each site $x$,
$$
              \mathbb E_\rho\|ML\|_4^4
                         \le C u_0^4\|L_1\|_4^4 .                  \tag{2}
$$
Indeed $\|ML\|_4^4=\|MLL^\dagger M^\dagger\|_{\rm HS}^2$.
The squared block at $x,y$ is bounded by
$\|M_x\|_{\rm HS}^2\|M_y\|_{\rm HS}^2
\|(L_1 L_1^\dagger)_{xy}\|^2$ since repetitions preserve
operator norm. Use Cauchy–Schwarz on the first two factors, bound
the last operator norm by the Hilbert–Schmidt norm, and sum over
the two sites. No independence of the errors at $x,y$ is used.

Write $Q=H_{II}F-F H_{II,\rm f}$ on the Wilson double. The stencil
splits into a bounded number of such multiplications followed by a
signed shift on all copies and a bounded spin matrix, including at
the two reflected crossings. By (2) and the fourth bond bound,
$$
 \mathbb E_\rho\|QL\|_4^4+
 \mathbb E_\rho\|(\mathcal B F-F\mathcal B_{\rm f})L\|_4^4
                         \le C u_0^4\|L_1\|_4^4 .                  \tag{3}
$$
For the second term use the fixed gapped contour of reflected
intervals §2. Each resolvent difference with $F$ in the middle
has the interacting resolvent on the left of $Q$ and a repeated
free resolvent on its right. Both are bounded on the contour,
the right one can be grouped with $L$, and Minkowski applies to
the fourth root in (3). The spin changes are constant and the
chirality term intertwines exactly.

For the end rows we have
$$
 \mathbb E_\rho\|\mathcal T F_{\rm end}-F\mathcal T_{\rm f}\|_4^4+
 \mathbb E_\rho\|\mathcal T^\dagger F-
                         F_{\rm end}\mathcal T_{\rm f}^\dagger\|_4^4
                                     \le C A u_0^4 .                \tag{4}
$$
At spectral argument $t$ in the first difference use the
resolvents at $\mathrm i t$ of end frames §1. The repeated free
resolvent applied to the end inclusion has single-copy fourth
power at most $C A/(1+t^2)^2$ by its rank and the Wilson gap.
With the other resolvent on the left, (3) gives
$C A u_0^4/(1+t^2)^4$ for the fourth power of the difference.

For the adjoint-row difference the left resolvent at
$-\mathrm i t$ is restricted to the two ends. Its norm on
input at distance $j$ from the nearer end is at most
$C e^{-cj}/\sqrt{1+t^2}$ by the depth conjugation in
[transmission (5)](overlap_frequency_transmission_dec20.md).
Here use the weight by distance to the nearer end, with adjacent
exponents differing by at most the same small constant.
Restrict $Q$ at its output to this layer. Its expected fourth
power is bounded by $C A u_0^4$ by summing the fourth powers
of the row blocks for each of its finitely many hops, since the
shift is unitary on copies. Multiply by the free resolvent norm
on the right and sum the fourth roots over $j$. This gives the
same bound at $t$. To pass to the integrated row $D$ of maps
$D(t)$, use $DD^\dagger=\int D(t)D(t)^\dagger dt/\pi$ and
$$
 (\mathbb E_\rho\|D\|_4^4)^{1/2}
     \le\int(\mathbb E_\rho\|D(t)\|_4^4)^{1/2}\,dt/\pi .
$$
For a column take adjoints. This proves (4).

## 2. One free resolvent on each side

For $|z-\mathrm i\tau|\le\tau/4$ or
$|z+\mathrm i\tau|\le\tau/4$ write $R_z=(\mathcal B-z)^{-1}$
and $L_z=(\mathcal B_{\rm f}-z)^{-1}\mathcal T_{\rm f}$.
On one copy,
$$
                     \|(L_z)_1\|_4^4\le C A\ell .                  \tag{5}
$$
Indeed at centered spatial momentum $p$ put
$g=\tau+|p|+1/d$. The singular gap at this momentum and the
end inequality $\|\mathcal T_{\rm f}^\dagger v\|^2
\le\|v\|\|\mathcal B_{\rm f}v\|$ in end frames §§2–3 give
$\|(L_z)_1(p)\|\le C g^{-1/2}$.
The free row has bounded squared Hilbert–Schmidt norm per $p$,
so $\|(L_z)_1(p)\|_{\rm HS}\le C/g$. These estimates hold
throughout the disks since $|x-z|\ge c(|x|+\tau)$ on the
real axis. Multiply the two squared bounds and sum $C g^{-3}$
over spatial momenta by the ball through $\tau\ge1/N$ and
dyadic shells above it. This proves (5).

Even with the random coisometry,
$\|L_z F_{\rm end}^\dagger\|_4^4\le C A\ell$ pointwise.
Expand the square of the Hilbert–Schmidt norm of
$F_{\rm end} L_z^\dagger L_z F_{\rm end}^\dagger$ in boundary
site blocks. The repeated kernel of $L_z^\dagger L_z$ is color
identity times the spin and spectral kernel. Its compression
at $x,y$ has color factor $F(x)F(y)^\dagger$ of norm at most
one on three colors. Thus the sum is bounded by the single-copy
sum including the fixed color factor. This argument also applies
to $L_{\bar z}$.

Take
$$
 X_z=F L_z F_{\rm end}^\dagger,\quad
 G_z=\mathcal T-(\mathcal B-z)X_z
    =\big[\mathcal T F_{\rm end}-F\mathcal T_{\rm f}
         -(\mathcal B F-F\mathcal B_{\rm f})L_z\big]F_{\rm end}^\dagger .
$$
Then $\|X_z\|_4^4\le C A\ell$ pointwise and
$\mathbb E_\rho\|G_z\|_4^4\le C A\ell u_0^4$ by (3)–(5).
Use $R_z\mathcal T=X_z+R_zG_z$ and its adjoint at $\bar z$:
$$
 \begin{aligned}
 \mathcal T^\dagger R_z\mathcal T-
      F_{\rm end}\mathcal T_{\rm f}^\dagger L_z F_{\rm end}^\dagger
 &= (\mathcal T^\dagger F-F_{\rm end}\mathcal T_{\rm f}^\dagger)
                          L_z F_{\rm end}^\dagger\\
 &\quad+X_{\bar z}^\dagger G_z+G_{\bar z}^\dagger R_z G_z .
 \end{aligned}                                                       \tag{6}
$$
The expected squared Hilbert–Schmidt norm of the first two
terms is bounded by $C A\ell u_0^2$ by Schatten Hölder and
Cauchy–Schwarz in the probability. For the third, using
$\|R_z\|\le2/\tau$, the bound is $C A\ell u_0^4/\tau^2$.
The full resolvent norm now multiplies two errors.

Cauchy's formula on each radius-$\tau/4$ circle gives the
same bound times $16/\tau^2$ for the squared norm of the
derivative of the left side at its center. Form the sum of
the values at $\pm\mathrm i\tau$ with coefficients $1/2$
and of the two derivatives with coefficients
$\tau/(4\mathrm i),-\tau/(4\mathrm i)$ respectively.
The scalar function is exactly $f_\tau$ in (1).
Use $u_0^2=\tau^{7/2}$ and $u_0^4/\tau^2=\tau^5$ to conclude.

## 3. A test depending only on one interval

Minimize the squared norm in (1) before expectation plus
$\tau^3/u_0^2$ times the sum of squared row errors on the
two outer spatial layers. Use the same finite copy count and
compact coisometry spaces as in end frames §4. This minimum is
measurable and has expectation at most $C A\tau^3$ by (1) and
the fourth bond estimate. Take two intervals with the same
outer orientation, each with this minimum and the rank plus
trace in transmitted volume (7) at most $L A\tau^3$, $L\ge1$.
Require the sum of squared adjoint link differences on the
common outer layer to be at most $L A u_0^2$. Then
$$
 \|P_{\rm out}(W_{I,m}-W_{I',m})P_{\rm out}\|_{\rm HS}^2
                                      \le C L A\tau^3 .             \tag{7}
$$
Indeed the minimizing rows satisfy end frames (6) with a
constant multiple of $L$. The free convolution estimate (5)
there only uses $\tau\ge1/N$ and $d\le N$ with the free gap
above. Its coordinate path argument gives squared cost
$C L A u_0^2\ell\le C L A\tau^3$ for the compressed free
difference. The two minima control the two regular errors.
For each trace error in transmitted volume (7), move slots above
one to the rank error and bound the remaining squared norm by
the trace norm. The true difference has norm at most two,
so the missing slots cost at most four per rank by interlacing.
This proves (7) even though the two minimizing frames need
not take values in the same copy space.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
