# The derivative of the original two-spin Ward numerator is nontrivial

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap B08.5 and D01.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 25 December 2026 UTC.
Input **5b68a615ce95646776648c8d61fc750656ae4262**
and [the original Ward prescription](ward_mass_response.md),
blob **bfeb3590a2e32586bb552a71563ea9ea547b0acd**.
Here $N$ denotes the fine side in sites as in
that prescription and $t$ the integer sink time.
Take $6\mid N$ and $N\ge3t$. We use both
$t=N/3$ and $t=(3a_N)^{-1}$ in the notation
of [trajectory §3](overlap_occupied_trajectory_dec24.md)
when returning to the fitted family. We prove
at every sufficiently large $t$, with a common
lower threshold, that
$$
 \boxed{\displaystyle
 \lim_{g\downarrow0}g^{-4}\partial_m
         (s_2\tau_1-s_1\tau_2)\big|_{m=0}>0,\qquad \beta=4/g^2 .}    \tag{1}
$$
The limit for each such pair $N,t$ is taken
at fixed finite regulator. Its use will be
nonidentity of an entire function of the
coupling, with no interchange of the two
limits.

## 1. The differentiated compact residue

Use [compact residue §1](ward_mass_compact_residue.md),
blob **07ae48c4ee037b91b210932b6d5b2c05734268b9**,
and [thermal signs](ward_mass_thermal_signs.md),
blob **9f793a490aa6be6d54071f1882c6fe4d77d57d98**.
The normalized current differences are taken
on the *whole* product of the two kernels.
Primes in this proof mean derivatives at bare
mass zero. Since $s_2=\tau_2=0$ there, the
derivative in (1) is $s_2'\tau_1-s_1\tau_2'$.
For the derivatives of the two vanishing
readings the denominator term vanishes.
Use the differentiated undivided cofactors.
They are continuous and bounded on the closed
collar at fixed $N$, by the polynomial identity
in the original Ward prescription. In the
absolute two-clover bound of compact residue
the product of the specified clovers still
costs at most $C_N S_W$. Therefore the same
central localization proof applies directly
to these new prefactors. On the central
thermal orbit the Pfaffian is nonzero and
its first derivative is zero by mass parity.
One may consequently differentiate the
central contraction there. This argument keeps
every saturated term in the original derivative
and uses no inverse on a singular field.

For the positive Gaussian exponent the spin
trace sign is that of thermal signs. With
$K=D^{-1}-1$ at the center,
$$
      (D_m^{-1})'=-K-K^2,\qquad D_m=m+(1-m)D .
$$
The vector part gives zero in the two differentiated
second traces by Clifford parity. At nonzero spatial
momentum $k$ use exactly $a,q,z,F$ of thermal signs:
$a$ here is $\sum_{\substack{i\\\mathrm{spatial\ axes}}}
(1-\cos k_i)$, $q^2=1+\sin k\cdot\sin k$ and
$z=\cos p$ for antiperiodic time angle $p$.
The scalar symbol from $-K^2$ is
$$
      (q^2-z^2)F(z)^2=1-2(a-z)F(z).
$$
Write $d\omega_F(u)$ for the unit positive measure
of the resolution of $F(z)$ by $(u-z)^{-1}$
in thermal signs. Its time transform for the
scalar symbol on an interior slice is
$$
            W(s)=2\int (u-a) H_u(s)\,d\omega_F(u).                  \tag{2}
$$
Indeed $(z-a)/(u-z)=(u-a)/(u-z)-1$ and the
constant has zero transform there. For each fixed
nonzero spatial momentum the interchange is
permitted since $(u-a)/(u-z)$ is bounded on
the support for each of the finite time modes.

## 2. Four traces with the original signs

Use the periodic $G,V$, antiperiodic $U,H$
and nonnegative coefficients $A,B,L$ of thermal
signs. The electric and magnetic oriented
bivectors are $P_i=\gamma_4\gamma_i$ and
$Q_{mn}=\gamma_m\gamma_n$ for $m<n$.
Before the centered difference and the common
spatial factor $N^{-3}$ the four residues,
each in units $g^2$, are
$$
 \begin{array}{c|r}
       \text{reading}&\text{undifferenced time function}\\ \hline
        \tau_1&-4(A G U+L V H)\\
        s_1&4(A-B)G U\\
        \tau_2'&4 A G W\\
        s_2'&-4(A+B)G W .
 \end{array}                                                       \tag{3}
$$
For the first line use the time-current trace
in thermal signs. In the second line
$P_i\gamma_4=-\gamma_i$ and
$Q_{mn}\gamma_4=\gamma_4Q_{mn}$. Thus the
electric part reverses the first line and
the magnetic diagonal gives $-4 B G U$.
The magnetic cross term cancels the electric
one, since
$$
 \operatorname{tr}(\gamma_4 Q_{mn}\gamma_j P_i)
       =\operatorname{tr}(\gamma_i\gamma_j Q_{mn})
       =4(\delta_{in}\delta_{jm}-\delta_{im}\delta_{jn})
$$
in the orthonormal spatial frame. For the
scalar derivative the second trace gives
$\operatorname{tr}(\gamma_4\gamma_i P_j)
=-4\delta_{ij}$, with the opposite sign for
the electric $S_4$ and
$\operatorname{tr}(\gamma_4 Q_{mn}\gamma_4 Q_{lr})
=-4\delta_{(mn),(lr)}$ for the magnetic
$S_4$ in ordered planes. Multiply by the
diagonal clover sums $-A G,B G$. The scalar
cross traces vanish. This proves (3).

At $k=0$ replace $AG,BG,LVH$ by $6/N,3/N,0$
respectively, including the constant commutator
and the missing gauge zero mode. Here $U=1$
and $W(s)=N-2s$: the scalar symbol is
$2/(1-z)-1$ and the limit at $u=1$ gives
$H_1(s)=N/2-s$. In particular the two first
traces have zero centered difference on this
mode, while the last two differences are
$-48/N$ and $72/N$, respectively, before
the spatial averaging. For all momenta
the clover contact at time one is absent
since $t-1\ge2$.
## 3. Positivity after the spatial sum

For one time function use
$\mathcal D f=(f(t-1)-f(t+1))/2$,
so the current prescription applies $-\mathcal D$.
Write a bar on a trace for its centered, spatially
averaged limit divided by $g^2$, also on a mass
derivative. By (3) and thermal signs,
$$
 \begin{aligned}
   \bar\tau_1&>0,\qquad \bar s_1+\bar\tau_1\ge0,\\
   -\bar\tau_2'&=\frac{4}{N^3}
            \sum_{\substack{k\\\mathrm{spatial\ modes}}}
                                      \mathcal D(A G W),\\
   \bar s_2'+\bar\tau_2'&=\frac{4}{N^3}
            \sum_{\substack{k\\\mathrm{spatial\ modes}}}
                                      \mathcal D(B G W).             \tag{4}
 \end{aligned}
$$
The second inequality on the first line uses
$4\mathcal D(B G U+L V H)$ term by term.
Use the separate rule of §2 at $k=0$ in
both sums. For $0<a\le1/2$ the measure in
(2) has $u\ge1$, so $W$ is positive decreasing
on the separated half period. Every term in
both sums there is nonnegative.

Here are uniform lower bounds on this positive
part as $t$ increases with $N\ge3t$. Take the
box of positive spatial angles $4/t\le k_i\le8/t$
in each of the three axes. Each contains at
least $2N/(\pi t)-1\ge(2/\pi-1/3)N/t$ grid
values. For $t\ge64$, $0<a\le96/t^2<1/2$.
On these angles
$$
      2k_i/\pi\le\sin k_i\le k_i,\qquad
      2k_i/\pi\le d_i=2\sin(k_i/2)\le k_i,\qquad
                       h_i=\cos(k_i/2)\ge1/2 .
$$
Thus $A,B\ge c/t^2$ by their displayed positive
sums in thermal signs. For
$\omega_b=\operatorname{arcosh}(1+a)$ and
$\omega_f=\operatorname{arcosh}q$ the two values
$t\omega_b,t\omega_f$ belong to a fixed compact
subinterval of $(0,\infty)$. In fact
$\omega_b=2\operatorname{arsinh}(\sqrt{2a}/2)$ and
$\omega_f=\operatorname{arsinh}|\sin k|$,
and $u/\sqrt{1+u^2}\le\operatorname{arsinh}u\le u$
for $u\ge0$. Hence
$$
       \mathcal D G=V(t)\ge c,\qquad
       H_q(t+1)\ge c t,\qquad U_q(t+1)\ge c .
$$
For example the numerator in $H_q(t+1)$ is
$e^{-\omega_f(t+1)}(1-e^{-\omega_f(N-2t-2)})$,
bounded below by a positive constant, and its
denominator is at most $C/t$. Use the atom
$(q-a)/q\ge1/2$ of the measure at $q$ to get
$W(t+1)\ge c t$, $U(t+1)\ge c$. In particular
$\mathcal D(GW)\ge W(t+1)\mathcal D G\ge c t$.
Each sum on the right in (4), including its
prefactor, receives at least $c t^{-4}$ from
the box. The same box gives
$\bar\tau_1\ge c t^{-5}$.

At $a>1/2$ the real-momentum square root in
$F$ is at least one by
[bands §2](overlap_occupied_bands_dec24.md).
Thus $F(z)\le1/a\le2$ and
$(q^2-z^2)F(z)^2\le16$.
The finite Fourier average has $|W(s)|\le16$.
Also $\omega_b\ge\operatorname{arcosh}(3/2)$,
so $|G(t\pm1)|\le C e^{-c t}$. The coefficients
$A,B$ are bounded and the spatial sum is an
average. The whole possible negative contribution
to either lower bound is therefore at most
$C e^{-c t}$. This avoids a sign assumption
on the high-momentum part of (2).

For sufficiently large $t$ both right sides
of (4) are strictly positive. In particular
$$
 \begin{aligned}
   \lim_{g\downarrow0}g^{-4}P'(0)
    &= (\bar s_2'+\bar\tau_2')\bar\tau_1
                   -(\bar s_1+\bar\tau_1)\bar\tau_2'\\
    &\ge c t^{-9}>0 .
 \end{aligned}                                                     \tag{5}
$$
This proves (1). All constants in the last
comparison concern the **residues**.

## 4. The common interacting point

Remove the common constant from each undivided
integral as in [fixed distance](fixed_distance_ward_volume.md),
blob **de226220e090f1900c02f9c4ab9d61177ef32bfa**.
The derivative of the product of undivided
readings is entire in $\beta$ by integration
on compact support. On the real massless
family it equals the squared unmarked vacuum
times $P'(0)$, since $P(0)$ is identically
zero. Thus (5) proves that this entire
function is not identically zero.

In (1)–(5) write $N_{\rm side}$ for the
side denoted there by $N$. For depth $N$
in [trajectory §1](overlap_occupied_trajectory_dec24.md)
apply these results with $N_{\rm side}=n_N(i)$. Require
the lower cutoff onset for the two separations
$1/3$ and $3^i/3$ to meet the common threshold
above. This is automatic on a tail independent
of $i$. The analytic bare coefficient of
trajectory (3)–(8) is nonconstant as a function
of the displaced physical target. As in
trajectory §3 the zeros of each new composition
are isolated. Exclude their countable union
in the **same** full-measure selection of
[target §2](overlap_division_target_dec24.md).
All earlier bounds and subsequence choices
can be used at this one target. At each
required cutoff and period the actual result is
$$
   \delta(0)=-c_2(0)\tau_1(0)\ne0,\qquad
   \mathfrak m(0)=0,\qquad
   \mathfrak m'(0)=
      \frac{s_2'(0)\tau_1(0)-s_1(0)\tau_2'(0)}
                         {-c_2(0)\tau_1(0)}\ne0 .                  \tag{6}
$$
Any differentiable retuning of the gauge
coupling through this point has the same
mass derivative, since $P(0,\beta)$ vanishes
identically. Unlike (5), (6) asserts neither
a sign nor a uniform lower bound on the
interacting derivative.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
