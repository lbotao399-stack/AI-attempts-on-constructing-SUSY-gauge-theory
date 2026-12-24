# Smaller changes of the spectral matrix at the physical mass

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14.1 at C18 and D01. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [the unrestricted law (1)](overlap_thermal_density_pressure_dec24.md)
and [the low count (1)–(2)](overlap_thermal_density_spectrum_dec24.md)
through **d7024fbcb31cb83f9568fa73ee883320c01c5d18**.
Keep $e^{-B\beta}\le m\le e^{-b_0\beta}$, $B>b_0>0$ fixed,
$A=\Gamma D$, $t=m/\sqrt{1-m^2}$,
$T=t(A-\mathrm i t)^{-1}$ and $B_t=\operatorname{Im}T$.
Use
$$
 \omega=\beta^{-19/40},\qquad d=\lceil C_1\beta/\omega\rceil,\qquad
                     L=\lceil\beta\ell^2\rceil
$$
with sufficiently large fixed $C_1$. Every log power below
is finite and independent of the field and the volume.

## 1. The compressed logarithm

For a fixed site set $I$, also denoting its projection
including all slots, let $M=I(A^2+t^2)I$ on its range,
$f(y)=\omega^6/(y+\omega^2)^3$, $\Phi(y)=-\log(1-f(y))$.
Then
$$
 \boxed{\displaystyle
 \mathbb E_m\operatorname{Tr}\Phi(M)
              \le C|\mathrm{sites}(I)|\,\ell^C\beta^{-19/10}.}     \tag{1}
$$
Apply [the compression argument (1)–(2)](overlap_thermal_probe_log_dec24.md)
with splitting point $v=\exp(-\beta^{9/10})$.
Convexity in each compressed eigenvector followed by translation
reduces the estimate to the full matrix per site. For a singular
value $x$ of $D$ above $\omega$, the integrand costs at most
$C(\omega/x)^6$. On successive doubling bands the expected
total cost divided by $V$ is at most $C\omega^4$ by the low count,
since $\rho\le\omega$. Below $\omega$ use
$1-f(y)\ge y/(y+\omega^2)$ and integrate the count at
$\omega e^{-z}$ through $\log(\omega/v)$, with the constant
endpoint cost through $\omega$. The per-site bound is
$$
 C(\omega^4+\rho^4\beta^{9/10})\le C\ell^C\beta^{-19/10}
$$
because $\rho^4=\ell^{20+K}\beta^{-14/5}$.
For $x\le v$ the additional positive log is bounded by
$\log(\sigma_x(D_v)^2/\sigma_x(D_m)^2)$ where
$\sigma_x(D_m)^2=m^2+(1-m^2)x^2$. This uses $v\ge m$,
$\sigma_x(D_v)\ge v$ and $\sigma_x(D_m)^2\le x^2+t^2$.
The total divided cost is at most
$$
 4 V^{-1}\mathbb E_m\log(p_v/p_m)
     \le 4 V^{-1}\log(Z_v/Z_0)
     \le C\ell^2\beta^{-19/10-1/100000}
$$
by Jensen, monotonicity and
[physical pressure (1)](overlap_scale_pressure_dec22.md)
since $\beta^{9/10}\ge C\lceil\beta^{3/4}\rceil\ell$
eventually. This includes the exact kernel of $D$.

## 2. Moving a slab or holding two buffers fixed

For two fields of the original marginal $\mathbb P_m$ which
coincide outside bonds meeting an axial slab of at most
$\lceil\beta/\omega\rceil$ slices, use a prime for the
second field. For $Y=T$, either Hermitian part, $mD_m^{-1}$
or their adjoints,
$$
 \boxed{\displaystyle
  \mathbb E\|Y'-Y\|_{\rm HS}^2
                \le C N^3\ell^C\beta^{-57/40}.}                    \tag{2}
$$
With two length-$d$ buffers as in [two buffers §1](overlap_thermal_probe_bridge_dec24.md),
let $X_1,X_2$ be the two exterior arrays at distance at least
$d/4$ from the buffers, $W$ all remaining links. For conditional
mutual information one has
$$
 \boxed{\displaystyle
  I_{\mathbb P_m}(X_1:X_2\mid W)
                  \le C N^3\ell^C\beta^{-57/40}.}                  \tag{3}
$$
The new length $d$ is larger than the earlier
$\lceil C_1\beta^{23/16}\rceil$. The stronger bound in (3)
is stated at this new separation.

Indeed the inverse splitting in compressed logarithm §2 uses
only the uniform exponential kernel of $A$, $0<\omega\le1$,
and a small fixed conjugating exponent $c\omega$. Thus it
retains norm $C\omega^{-2}e^h$ at rank cost
$C\operatorname{Tr}\Phi(M)/h$. Enlarge the changed slab
twice by $d$ as in [the response (2)](overlap_thermal_probe_response_dec24.md).
For $h=b_0\beta/8$, the expected rank divided by $N^3$ is
at most
$$
 C(d/\beta)\ell^C\beta^{-19/10}
                         \le C'\ell^C\beta^{-57/40}
$$
by (1). The retained products there still cost at most
$C N^3 d\,\omega^{-8}e^{4h}t^2+C V e^{-c d}/t^2$
in squared Hilbert–Schmidt norm. Both are negligible since
$\log N\le C\beta$, $e^{4h}t^2\le 2 e^{-3b_0\beta/2}$
and $d/\beta\to\infty$. The adjoint and mass formula of
[one passage (5)](overlap_thermal_probe_passage_dec24.md)
give (2) for every listed choice.

For (3) use the sign polynomial on the buffers from two
buffers §2, of range $O(\beta)<d/10$ eventually. The log
trace on the squared compression changes by at most $C/V$
since $|\Phi'(y)|\le3/y$ and the matrix perturbation is at
most $V^{-2}t^2$. The split at $h=\beta$ leaves transmission
norm $C\omega^{-2}\exp(\beta-c\omega(d-O(\beta)))\le V^{-2}t^2$
for $C_1$ sufficiently large. The expected rank uses the
same factor $d/\beta$ as above. The product conditional,
rank-$r$ Schur truncation and $4^r$ separated determinant
terms in two buffers §3 now cost $C(1+\mathbb E_m r)$.
This proves (3) with the original Majorana fourth root of
the squared determinant.

## 3. A physical line

For $X$ the internal axial links and interior transverse links
of an interval of $L$ or $L+1$ slices, let $d_m(X)$ be the
mean divergence of its conditional law given all other links
from the pure conditional. Then
$$
                    d_m(X)\le C N^3\ell^C\beta^{-4/5}.              \tag{4}
$$
Use the proof of [stopped entropy §§1–2](overlap_thermal_probe_entropy_dec24.md)
with just its root entropy changed. Indeed Jensen and the
second moment in the new vacuum estimate give
$D_{\rm KL}(\mathbb P_m\Vert\mathbb P_{\rm g})\le C V s_*$.
One may keep **all** older short-separation bounds and the
older stopping depth there. Thus the three costs per line
are bounded respectively by
$$
         C L s_*,\qquad C\ell^4(\ell^{33}\beta^{-3/2})^{3/4},
                       \qquad C\ell^{53}\beta^{-21/16}.
$$
They give (4) with the stated leading power. In particular
the bound for [a single unpaired passage (1)](overlap_thermal_probe_passage_dec24.md)
at the physical $t$ becomes
$$
        |\mathbb E_m\langle v,Y w\rangle|
                       \le C(1+q)\ell^C\beta^{-2/5}                \tag{5}
$$
for its columns, with $q$ the bound on axial lines per path.
The Gaussian comparison for a moving matrix uses (2), smaller
than (4) per line. The pure squared means cost
$C(e^{-cL/\beta}+1/\beta)$. Insert these three bounds before
the square root in stopped entropy §3. The conclusion applies
also to the unit matrix, with no moving Gaussian cost then.

[Finite checks](check_overlap_thermal_density_dec24.py) include
the rational power balances. A shorter passage at
$L=o(\beta)$ does not follow, and (1) is a logarithmic bound,
not decay of the physical small-cell reading.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
