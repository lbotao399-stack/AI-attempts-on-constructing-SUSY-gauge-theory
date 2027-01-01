# A two-scale test for the nonperturbative square on index zero

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Use the hypotheses of [Resolved powers](resolved-powers.md),
[Sectors](../overlap_adjoint_20261205/overlap_schedule_sectors_dec26.md)
and the AP mass calibration. Independent review pending.

We give a necessary and sufficient family of strict inequalities
for $\xi>0$ using the **zero** index alone. It involves no Fourier
subtractions across gauge copies. The sign of any one strict
witness suffices. We also bound its error using a supercurrent
two-point function. These are conditional tests of the selected
theory. No witness value is assumed.

## 1. A positive lattice measurement

Take a nonnegative smooth compact profile $f$ of integral one
strictly in $x_4>0$. Write $\theta x$ for time reflection and
$f_R(x)=R^{-4}f(x/R)$. Set
\[
          d_-=\min_{x,y\in\operatorname{supp} f}|x-\theta y|>0 .
\]
Use the AP fine gauge measure $d\mu$ **before** inserting the
Majorana Pfaffian, and $\Pi$ the occupied Wilson projection.
In the site, color and chiral quaternionic frame let $S_+$ be
the set of all positive lines. For a set $I$ put
\[
       p(I)={\bf1}_{|I|=\operatorname{rank}_{\mathbb H}\Pi}
                    \det_{\mathbb H}\Pi_{I,I}.
\]
This is the Moore determinant on a positive compression. Write $x_i$
for the site of a line, in physical units. Measure
\[
 \begin{split}
 U_R&=\int d\mu
     \sum_{i\in S_+,\, j\notin S_+} f_R(\theta x_i) f_R(x_j)
                        p\big((S_+\setminus\{i\})\cup\{j\}\big),\\
 V&=\int d\mu\,p(S_+),\qquad
                 G_f(R)=\lim_{d\to\infty}\lim_{N\to\infty}
                                       z_{N,d}^2 U_R/V .              \tag{1}
 \end{split}
\]
The plane can be chosen with the allowed microscopic offsets and
converge to the indicated plane. Use fixed $R$ through both limits.

Indeed [Occupation (1)](../overlap_adjoint_20261205/chiral_occupation_source_integral.md)
assigns to a centered pair of opposite mass marks the coefficient
of exactly those two mismatches. Equivalently the two plus creators
and two minus removals in
[Words (1)–(3)](../overlap_adjoint_20261205/overlap_occupied_words_dec24.md)
select that paired minor. The two spin signs of $C$ and the reversal
on the minus removals give plus. The field-order phase on four slots
is one. These identities at a fixed gauge field apply to the AP
signs because the two projections still commute with the same
quaternionic structure. Reflection exchanges the signed mass marks
by [Plane (3)](../overlap_adjoint_20261205/overlap_gram_plane_dec25.md).
Use $A=\mathsf M_-$ in the positive half, with the common magnitude
of the two calibrations from
[Pure lifts §1](../overlap_adjoint_20261205/overlap_np_charged_saturation_continuum_target_dec26.md).
Thus $G_f(R)$ is the squared reflected norm of $A(f_R)$. There is
no coincidence subtraction between the two profiles.

Both integrals in (1) use only $\nu=0$, since the rank required
is $|S_+|$. The summands of $U_R$ remain nonnegative even at an
accidental kernel where $p(S_+)=0$. In particular evaluating a
random inverse propagator under the massless normalized density
requires separate justification at that locus. Formula (1) uses
no inverse. The strict test uses the **same** $z_{N,d}$ and $V$ at
both scales. Neither has to be determined to compare the two
positive readings as a ratio.

## 2. A monotone lower bound

For $b>1$ put
\[
        L_{f,b}(R)=\frac{b^2G_f(bR)-G_f(R)}{b^2-1}.
\]
Then
\[
 \boxed{\quad \max(0,L_{f,b}(R))\le \xi \le G_f(bR),\qquad
              L_{f,b}(R)\nearrow\xi,\quad G_f(bR)\searrow\xi .
        \quad}                                                       \tag{2}
\]
In particular for **every** fixed choice of $f$ and $b$,
\[
 \xi>0\quad\Longleftrightarrow\quad
       \text{for some fixed }R>0,\quad b^2G_f(bR)>G_f(R).              \tag{3}
\]
It suffices to take $R=2^n R_0$, $n\ge0$. For intervals
$G_f(R)\in[l_0,h_0]$, $G_f(bR)\in[l_1,h_1]$, one can use
$(b^2l_1-h_0)/(b^2-1)$ as the lower endpoint. The intervals must
already include the errors in the two ordered limits. A sign test
on one regulator alone need not be preserved.

**Proof of the vacuum coefficient.** Let $P$ project on $H=0$.
By Sectors Theorems 1–4, $P\varphi P$ acts by a bounded scalar
function $v$ on the space of invariant vectors and $P A P$ acts by
its conjugate, in unit-integral smearing. The product of the two
chiral fields $\varphi,\varphi$ between such vectors at distinct
points acts by $v^2$, by the sector Ward identity, Sectors (6).
For the time-zero pair one may first smear at separated spatial
points, or use the bounded compression of the point form with heat
margins. The disintegrated identity holds on the invariant space by
testing central bounded multiples of the vacuum. By (1) of Resolved
powers its value is $\xi P$, since both charges kill $P$. Hence
$v^2=\xi$ almost everywhere. The positive signed-pair formula
for the pure calibrated marks gives $\xi\ge0$. Thus the entire
zero-energy coefficient of the reflected mixed pair is
$\int |v|^2\,d\mu_{\rm sec}=\xi$, including in a nonpure vacuum.
No assumption that there are exactly two irreducible sectors is
needed.

**Nonzero spectrum.** For clarity we give the scalar spectral step.
The two-point distribution of the local scalar and its adjoint is
of positive type by Hilbert positivity, and tempered by the energy
bounds. Its momentum measure is positive, Lorentz invariant and
supported on the forward cone. Separate the origin. On the rest
disintegrate by $s=(p^0)^2-|\mathbf p|^2$. On each orbit the invariant
measure is a multiple of $d^3\mathbf p/(2\sqrt{s+|\mathbf p|^2})$,
including the punctured null orbit. To see the normalization, restrict
the Lorentz invariant measure $d^4p\,\delta(p^2-s)$ to $p^0>0$.
Uniqueness up to scale follows by lifting to the Lorentz group with
Haar measure along each stabilizer. For a locally finite disintegration
one can first weight by a strictly positive rapidly decreasing
function of $p$, disintegrate the finite measure, then divide by
that function on compact subsets. Use a countable dense group and
continuity on compact tests to obtain invariance on almost all
fibers. Absorb constants into a positive mass measure $\rho$.

At Euclidean distance $T>0$ the nonzero part is therefore a
positive mixture of the kernels
\[
 \begin{aligned}
 \Delta_s(T)
  &=\frac1{4\pi^2}\int_0^\infty
               \frac{p^2}{\sqrt{p^2+s}}e^{-T\sqrt{p^2+s}}\,dp\\
  &=\frac1{4\pi^2 T^2}\int_0^\infty
                       e^{-u-s T^2/(4u)}\,du .                       \tag{4}
 \end{aligned}
\]
The first formula follows by the positive time semigroup, followed
by Euclidean rotations. For the second, insert
$e^{-T E}/E=\pi^{-1/2}\int_0^\infty
 a^{-1/2}\exp(-a E^2-T^2/(4a))\,da$,
integrate the Gaussian and put $u=T^2/(4a)$. All integrals are
nonnegative. The point limits at positive distances exist by the
field estimates. This gives
\[
 G_f(R)=\xi+\iint f(x)f(y)\int_{[0,\infty)}
             \Delta_s(R|x-\theta y|)\,d\rho(s)\,dx\,dy .
\]
Consequently $tG_f(\sqrt t)-\xi t$ is a nonnegative decreasing
convex function on $t>0$, being a positive mixture of decreasing
exponentials. Its secant slope between $t$ and $b^2t$ is nonpositive
and nondecreasing as both arguments increase. Its absolute value
is at most its value at $t$ divided by $(b^2-1)t$, which tends to
zero as $t\to\infty$. This proves (2)–(3). A null atom away from
zero momentum would cancel in the lower endpoint.
## 3. A second bound with an independently calibrated current

Write $A=\bar\varphi$ in the conventions of
[Anomaly (1)–(6)](../overlap_adjoint_20261205/overlap_np_anomaly_excludes_chiral_lightcone_dec26.md).
Set $C_A=2a/(|d_A|^2s_0^2)$ there and let
\[
      J(r)=\sum_{\beta,\dot\beta}
                 \|[J_{\beta\dot\beta\beta}(\delta_{r e_4/2})]\|^2 .
\]
The insertions use the actual four indicated current components
with no sum within one label. They are reflected at separation
$r>0$. The anomaly coefficient must be in the **same units** as
the mass and current insertions. For $T=d_-R\ge4r$,
\[
    0\le G_f(R)-\xi\le
                  \frac{C_A r^5}{36 T^4}\, J(r).                     \tag{5}
\]
Thus a current reading at one separation suffices to bound the
error of the neutral estimate at every larger scale with the
indicated margin. In particular this gives an independent finite
lower endpoint even when the secant bound straddles zero.

**Proof.** The Gram inequality Anomaly (5) follows by inserting
each of the four supercurrent states into the anticommutator and
projecting onto the smaller eigenline of $H+\mathbf P\cdot\sigma$.
It excludes nonzero null mass for $A$ and bounds the nonzero
spectral integral with weight $(E+p)^3/s$ by $C_AJ(r)$ for the
mass state at $r e_4/2$. Here $E=\sqrt{p^2+s}$ and $p=|\mathbf p|$.
Use smooth point approximants in that inequality. Their positive-time
vectors converge in norm by the separated point theorem. On the
left first truncate the nonnegative spectral multiplier and then
increase the truncation. In the normalization of (4), this gives
\[
 \frac{1}{4\pi^2}\int_{s>0}\frac{d\rho(s)}s\int_0^\infty
                   p^2\frac{(E+p)^3}{E}e^{-rE}\,dp
                         \le C_A J(r).
\]
Since $(E+p)^3/E\ge8p^2$ and $E\le p+\sqrt s$, the inner integral
is at least $192 r^{-5} e^{-r\sqrt s}$. For $u^2+v^2=1$ with
$u,v>0$, $E\ge up+v\sqrt s$ gives the upper bound
$4\pi^2\Delta_s(T)\le e^{-vT\sqrt s}/(u^2 T^2)$. Divide this by
the lower bound including the factor $1/s$. For $vT>r$ use
\[
  \sup_{s>0} s e^{-(vT-r)\sqrt s}
       =\frac{4}{\exp(2)(vT-r)^2}.
\]
The ratio is at most
$r^5/(48\exp(2)u^2T^2(vT-r)^2)$. Taking $v=3/4$, $u^2=7/16$
and $T\ge4r$ gives (5), since $\exp(2)>7$. Monotonicity of
$\Delta_s$ and unit mass of $f$ allow the smallest distance in
the two supports. This argument does not require a gap.

## 4. What is measured

The neutral lower endpoints and the direct pure signed pair have
different statistical and analytic requirements. A strict lower
endpoint in (2) or (5) would imply strict positivity in the
signed $\nu=\pm4$ measurements and hence the first lifting under
the physical comparison hypotheses. The zero-index observable
does not identify a lowering term of the charge matrix by itself.
In particular the ultraviolet leading term proportional to
$R^{-6}(\log(1/R))^{-2}$ gives a *negative* secant for small $R$
at fixed $b$. The
[finite positive-mass archive](../overlap_adjoint_20261205/np_mass_ladder_dec26/README.md)
uses a different mass and finite regulator and supplies no
intervals of the required kind.
