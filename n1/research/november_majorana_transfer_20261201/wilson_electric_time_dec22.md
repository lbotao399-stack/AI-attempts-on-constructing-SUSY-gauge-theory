# The original four-leaf electric covariance summed through physical time

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201. Wilson–Majorana C14,
C18 at D01–D03. Human operator Li Botao. OpenAI Codex GPT-6
/root, 23 December 2026 UTC. [Target](wilson_electric_time_target_dec22.md).
Use [energy §§1–3](wilson_electric_energy_dec22.md) and
[the tail (1)–(6)](wilson_electric_tail_dec22.md), including
the spin comparison (1) of energy.

## 1. Estimate on the physical tree

Use the signed Wilson cube
$a=(36\cdot3^j)^{-1}$, $b=3^j$, $N=36b^2$, $\beta=4\log N$.
The ternary cell has physical side $ab=1/36$. Keep the
[original tags and paths (1)–(2)](wilson_raw_hierarchy_dec22.md).
Use time offsets $0\le t,t'<b$ and spatial offsets $x,y$ in
$[0,H)^3$ for **any fixed** positive integer $H$. Take the
actual adjoint transports $R_{t,x},R_{t',y}$ back to the
corner. Write $i,j'$ for spatial axes. The entry with the
color metric contracted and divided by three is
$$
 C_{ij'}(t,x;t',y)=
  \frac1{3g^2}\left\langle
       R_{t,x} F_{0i}(t,x)\cdot R_{t',y} F_{0j'}(t',y)
                                                  \right\rangle .
$$
All four leaves in each clover are included. Write
$P^{\rm cl}$ for the infinite-lattice clover projection
in [raw contact (1)](wilson_raw_contact_dec22.md), blob
**2d1df00f8f9f1c5991406ef89a9663de21c5bab2**.
Then
$$
 \boxed{\displaystyle
 \max_{\substack{t,x,y,i,j'\\{\rm allowed\ offsets,\ axes}}}
 \sum_{\substack{0\le t'<b\\{\rm time\ sites}}}
   \left| C_{ij'}(t,x;t',y)
         -P^{\rm cl}_{0i,0j'}(t-t',x-y)\right|\ \longrightarrow 0 .} \tag{1}
$$
The same holds with the two time arguments exchanged. Thus
the full matrix converges to the corresponding restriction of
the projection in operator norm for the counting inner product
on these labels. The proof applies to any segment of at most
$N/2$ time sites with a common vertical stem and bounded
endpoint paths as specified below. In particular time length
can be much larger than any power of $\beta$.

## 2. From a marker to a column

Fix a ternary power $D\ge H$, independent of the cutoff.
By [the tree rule §2](wilson_forest_graph_dec19.md), blob
**17336b63f6d519212d81c20df53a13e27271723e**, all digits at
places at least $D$ are spatially zero. Hence the path starts
vertically to time $D\lfloor t/D\rfloor$ at spatial site
$o=0$. Its remainder has length at most $4D$. After common
vertical prefixes cancel, the relative transport uses only
a vertical line at $o$ and a bounded endpoint path at each
end. The proof allows any fixed finite collection of these
endpoint patterns, also with short returns in time. Equivalently
move the attachment point along the vertical line to time $t$
and include the reversed extra piece in the pattern. This
identity holds before taking the thermal reading.

Place the pattern within $[t-L,t+L]$ with a fixed integer
$L>4D+4$ enlarged if necessary. Carry its adjoint along the
line to the end of this interval facing the other insertion.
The column toward the gap has width $s=2L$ as in tail §1,
with the other end neutral. For opposite orientation take
the adjoint of the reverse interval. We show that each such
column $M$ satisfies tail (1) and the stronger tail (3)
with $M$ in place of $X$.

On one temporal transition fix temporal gauge and write $U,V$
for the two successive spatial configurations in the written
order. For an oriented bond $e$ out of the spatial center put
$x_e(U,V)=\boldsymbol q(V_e U_e^{-1})/\sqrt h$, with
$h=1/\beta$. The exact four contributions to $F_{0i}/g$ at time
$t$ are
$$
  \frac14\left[
   x_{+i}(U_t,U_{t+1})+x_{+i}(U_{t-1},U_t)
  -x_{-i}(U_t,U_{t+1})-x_{-i}(U_{t-1},U_t)\right].                 \tag{2}
$$
Here $-i$ uses the bond from the center to its negative
neighbor. For instance the third ordered path in the
[clover (4)](../stage30_20261124/wilson/ward/current_and_ward.md)
has product $U_{t-1,-i}U_{t,-i}^{-1}$, the inverse of the
backward-time relative link used in (2). The fourth has
$U_{t,-i}U_{t+1,-i}^{-1}$. The first two have the displayed
positive products. The generator $-{\rm i}\sigma_k/2$ and
$g=2/\sqrt\beta$ give precisely $1/4$ on the scaled vector.
Under interval reversal $x_e(V,U)=-x_e(U,V)$.

For each leaf choose, at the side of its transition facing
the gap, a fixed spatial path from its base back to $o$.
Extend vertically along $o$ to the open end. If this requires
moving the base of the face one step in time at that same
spatial site, conjugate by the temporal link there. In temporal
gauge this changes nothing. In the product with the clover,
replace the prescribed path by this chosen one. Their difference
is a sum with one extra **unscaled** face difference by
sorting a fixed closed path in the lift and cancelling inverses.
For the adjoint, telescope the two fundamental matrices.
Consequently the original column is a sum of terms
$$
                  \pm\tfrac14\mathcal R_o^d X+\sqrt h\,W,          \tag{3}
$$
where $d\ge0$ is a fixed number of adjoint transitions between
the leaf and the open end. The neutral padding cancels against
the right power of $\Lambda$. The column $X$ is exactly (5) of
energy divided by $\sqrt h$ on the marked transfer, as in
tail §2. Each $W$ is a column of tail §1 with two scaled face
differences including the original leaf. The equality permits
the fixed sum of such remainders. There is no bound on a
path length growing with $N$ in the sorting step.

The whole column satisfies (3) of energy and (1) of the tail
directly. On the interval of tail (3), $r^d\le1$ and
$h/(1-r)\le1/\kappa$. The contribution of each remainder to
that squared estimate tends to zero by tail (1), and that of
each leading term by tail (3). Cauchy–Schwarz on the fixed sum
proves the asserted stronger estimate. In particular the
path replacement alone, with just a bounded norm for $W$,
would not justify discarding it in this sum.

## 3. Summing the separation and keeping the contacts

For two disjoint intervals let $k=|t-t'|-2L\ge0$ be the
number of adjoint transitions between them. With columns
$M,M'$ as above their contracted reading before division by
three is
$$
 \frac{\operatorname{Tr}[(M\Lambda^s)^\dagger T_o^k
                          (M'\Lambda^s)\Lambda^{N-2s-k}]}{Z_1}
       =\langle M,\mathcal R_o^k M'\rangle_w .                      \tag{4}
$$
Every reversal sign stays in the corresponding column.
The formula includes $k=0$ with a common boundary slice.
For $k\le N/2$ the part above $1-\kappa h$ is exponentially
small in $Nh$ by energy (4) at both ends. It remains so after
summing $N$ separations. For $k\ge K$ below that threshold
bound the absolute value by half the two squared readings.
In their geometric sums the region $r\le1-\delta$ costs
$C(1-\delta)^K/\delta$ by tail (1). The region
$1-\delta\le r\le1-\kappa h$ costs the integrals just proved
small in §2. There are finitely many patterns, so one can
sum the bound over them before using the geometric series.
First take the upper limit in $N$, then increase $K$ at
fixed $\delta$, then decrease $\delta$. This yields uniform
absolute tightness in the time separation.

For each fixed separation the canceled paths have bounded
support. The patch theorem of tail §1 yields exactly
$P^{\rm cl}_{0i,0j'}(t-t',x-y)$, since all unscaled transports
become identity. It applies without splitting overlapping
intervals. In particular it includes the same face and all
pairs at a common site. For a single oriented elementary face
the diagonal limit per color is $1/2$ by symmetry of the
four axes in the curl projection. On a vertical line the
separated elementary readings with identical orientation
have a minus sign in (4) when the two patterns differ just
by reflection, because the imaginary quaternion reverses.
Replacing the common-transition term by this formula would
give the wrong diagonal.

For fixed offsets Fatou on finite sets of separations gives
the same tail control for $P^{\rm cl}$, taking the first
time far from both boundaries. Equivalently its decay
follows from the Fourier symbol by the annulus estimate in
[variation §2](wilson_log_variation_dec22.md). Taking a
bounded range first proves (1). Interchanging the two
indices gives the column version. The counting operator
bound follows by the row and column sum inequality, since
the number of transverse labels is fixed.

## 4. The zero-frequency coefficient

Use $u_i=4\sin^2(p_i/2)$ for spatial momentum component $p_i$,
$u$ their sum over the three spatial axes, and
$c_i=\cos(p_i/2)$. Absolute time summability gives
$$
 \boxed{\begin{aligned}
 \lim_{N\to\infty}\frac1b
     \sum_{\substack{0\le t,t'<b\\{\rm time\ sites}}}
                       C_{ij'}(t,x;t',y)
   &=\int_{[-\pi,\pi]^3} e^{{\rm i}p\cdot(x-y)}
           \frac{\sin p_i\sin p_{j'}}{u}\frac{d^3p}{(2\pi)^3}.
 \end{aligned}}                                                      \tag{5}
$$
Indeed the relative-time multiplicity divided by $b$ is
$(1-|n|/b)_+$ at lag $n$. The time Fourier sum evaluates
the clover symbol at frequency zero: the spatial integral
is continuous there by boundedness and dominated convergence.
At that frequency the electric block of the curl projection
is the longitudinal spatial projection. Each clover supplies
$c_i$ on its own spatial axis, so $c_i\,2\sin(p_i/2)=\sin p_i$.
Use value zero on $u=0$. The same argument with a smooth
joint time profile on the physical interval multiplies the
right side by $36\int_0^{1/36}\Phi(t,t)\,dt$ for the
normalization $1/b$ in (5).

At $x=y$ the off-plane entries vanish by reflection. For
$i=j'$ this is strictly between zero and $1/3$, since
$\sin^2 p_i=u_i c_i^2$ and the integral of $u_i/u$ is $1/3$.
For the **single elementary positive face** the analogous
per-color coefficient is exactly $1/3$ (no $c_i^2$). Hence
the sum of its positive-lag readings in the limit is
$(1/3-1/2)/2=-1/12$. These are different observables.

Equation (5) uses the counting average for testing the time
sum. The original site weights in the physical generating
functional still contribute $a^4$ per pair. No spatial
aperture limit was taken. In particular the bound is not
uniform in the number or lengths of the different spatial
paths.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
