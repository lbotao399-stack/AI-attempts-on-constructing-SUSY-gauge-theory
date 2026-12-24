# Enlarging the thermal period with the same microscopic collars and test momenta

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap C18 at C16–17.
Operator Li Botao. OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [the first boxes (1)–(5)](overlap_division_small_dec24.md)
and [trajectory (1)–(9)](overlap_occupied_trajectory_dec24.md).
The argument adapts [November (123.2), (123.5)–(123.7)](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02).
The original collar is fixed on all histories. No change
of microscopic prescription is needed at the final target.

## 1. Comparison of two representations

Write $L=3^k$. For $i\ge k$ compare $(i,N)$ with
$(i-k,N+1)$. Primed quantities refer to the second
history. The level $s$ of the first is level $s+1$
of the second, as sets of lattice sites with their links
and spin sign. Indeed
$$
          n_0\,3^i L^s=n_0\,3^{i-k} L^{s+1}.
$$
The width from the microscopic cutoff is $L^{N-s}$ in
both. Physical lengths differ by $L$ in this comparison.
The dimensionless integration and the microscopic measure
at equal bare coupling coincide. In particular the
Ward insertion at a fixed physical separation is **not**
transported in the comparison.

Use the same fixed gauge predictor, repair geometry and
stencils for both histories, the momenta of
[wave §1](overlap_occupied_wave_dec24.md) at **every** level
and the same choices for all stationary data common to
the two histories. The parameter bands, weak thresholds
and supports used to bound the corrections need not
coincide. The exact transition on kets at given real
coupling and trial wave is independent of these thresholds.
In fact the new link density is the normalized noise in
November §7.1. Its predictors and minimizing branch constants
are fixed before comparison. Use the raw input tree of
[integrand §1](overlap_occupied_integrand_dec24.md).
The compatible column uses this tree, the prescribed
output repair with the fixed $t_{\rm rep}$ of
[repair §1](overlap_occupied_repair_dec24.md) and its
fixed cutoff $d_0$ of repair (1). No running threshold
enters the substitution itself. A transition first
integrates the old repair tags. An input gauge density
as a ket after these integrations determines the
new density, which may have new output tags. This is
where using the **raw** fine tree matters.

Suppose the same microscopic coupling is used and the
couplings from the fine end down to the input of a
shared step agree. If previous waves agree as well,
then at any common trial wave its output density is
identical. At identity its projected two-excitation
coefficient divided by the paired-line scalar is
the full projected regular two-leg coefficient. The
scalar and the displacement at identity have the
properties used in [readings (2)](overlap_occupied_readings_dec24.md).
Consequently the wave test is identical in both
representations. Equality holds at the relevant
thermal momenta, even if the two values assigned to
a centered tie are obtained from different support
expansions. The radius $r_z$ of wave §3 is a fixed
multiple of $w(x_s)$ with common $L,h$. For adjacent
arguments $x_s$ and $x_s+\ell$ their ratio lies
between $1/2$ and $2$. Each solution has modulus at
most $3r_z/32$ and both are inside both uniqueness
half-disks. Thus these waves agree. At the fitted
wave the paired scalar near identity then agrees,
and the two subtractions and denominator in trajectory
(2) are identical since their stationary prescriptions
are the same. It follows that the fitted inverse
couplings on output agree as well. This argument
uses the complete density and the fixed-frequency
readings, without comparing two assignments of
individual exceptional coefficients.

## 2. Restriction of the solution

Use a real $|y|\le1/8$ as argument of $D_{i-k,N+1}$.
For the restricted vector put
$$
 t=(\beta'_1-x)/R_x,\qquad
             |t|\le |y|+(|m'_0|+d_0^{\rm err})/R_x\le1/4,
$$
where $m'_0$ is the stationary increment and
$d_0^{\rm err}=C_{L,h}/S_x$ the error bound of
[trajectory (4)](overlap_occupied_trajectory_dec24.md).
This error is distinct from the fixed column cutoff.
The last inequality holds after delay in $x$ since
$|m'_0|\le C_L$. The shared stationary increments
agree by the same width, geometry, period and germ.
Hence the comparison centers of trajectory §2 obey
$c'_{s+1}=c_s-m'_0$. By the bound there for the image
of the fixed point and $r_{s+1}\le2r_s$,
$$
 |\beta'_{s+1}-c_s|
   \le r_0/8+(r_{s+1}-r_0)/4+|m'_0|\le r_s .                        \tag{1}
$$
Here $r_s=x_s/(1+\log x_s)^{30}$ and we took
$|m'_0|\le r_0/2$. Thus the restricted vector can
be used as a trial vector in the first description.
Start with it, at the same bare coefficient
$\beta'_{N+1}-2\kappa$. Apply §1 from the fine
end. At each shared step the fitted output equals
the corresponding primed coupling. In particular
the trial equations hold all the way to $\beta'_1$.
Uniqueness in trajectory (4) identifies the solution
for $(i,N)$ at $t$. This does not equate a trial
density with an iterated physical one before checking
its equations.

The partition functions coincide without compensation.
At identity the pairing with the common reference
gives $e^{u_0+(R_0)_\emptyset(1)}$ up to identical
stationary gauge and scalar factors. There are no
flags. The scalar arrays are bounded by reset (1)
in both descriptions. Thus at real parameters
$$
 |u_0-u'_1|\le [w(x)+w(x+\ell)] V_0/1000 .
$$
The extra step costs
$|u'_1-u'_0|\le C_{L,h}(1+\log(x+\ell))V_0/L^4$.
In particular there is a common finite $\eta$ with
$$
           D_{i,N}(t)\ge e^{-\eta V_0}D_{i-k,N+1}(y),\qquad
        |y|\le1/8,\quad |t|\le1/4 .                                 \tag{2}
$$
These comparisons use adjacent arguments only.
The bare action and its collar do not use a
period-dependent support test based on the nominal
comparison value. The estimates hold for every $N\ge1$.

## 3. Keeping the real interval fixed

Take $M$ from first boxes (1) and
$\theta=1-\log4/\log7$. For a holomorphic $D$ bounded
by $e^{M V_0}$ in the unit disk with modulus at most
$e^{-A V_0}$ on the real interval $[-1/8,1/8]$,
apply three lines to $D((e^\zeta+e^{-\zeta})/16)$
on $0\le\operatorname{Re}\zeta\le\log7$. The left
edge lies in that real interval, the whole image
has modulus at most $(7+1/7)/16<1$, and the real
interval $[-1/4,1/4]$ is covered from
$\operatorname{Re}\zeta\le\log4$. The resulting
bound there is
$$
              |D|\le e^{[M-\theta(M+A)]V_0}.
$$
Since $\theta>L^{-4}$, fix $A\ge A_0$ with
$\theta(M+A)> M+\eta+A/L^4$. Then
$$
 \boxed{\displaystyle
 \max_{\substack{|y|\le1/8\\y\ \mathrm{real}}}D_{i,N}(y)
          \ge e^{-A V_0}\qquad(i\ge0,\ N\ge1).}                      \tag{3}
$$
Use first boxes (5) in each residue $0\le i<k$.
At the next period exponent $i$ take a maximizing
argument for $(i-k,N+1)$. Equation (2) gives a
value at least $\exp[-(\eta+A/L^4)V_0]$ at
some $|t|\le1/4$. Failure of (3) would give a
strictly smaller value by the strip bound. This
proves the induction simultaneously in all depths.
The maximizing argument in (3) is still allowed
to depend on both $i$ and $N$.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
