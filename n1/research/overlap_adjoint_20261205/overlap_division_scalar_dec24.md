# Full-diagonal scalar terms and a summable remainder in physical coordinates

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap C17, C14.2 and C18.
Li Botao, operator. OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [collision (1)–(11)](overlap_division_collision_dec24.md)
through **a0e2e452c9c86023110a89c4f17e8e0f9fd46289** and
[tests §1](overlap_division_tests_dec24.md). The scalar
calculation is in the exponent. This retains the products
of overlapping lower counterterms on expansion of the
renormalized functional.

## 1. Scalar that must be paid

Use compact physical tests supported in a common box
$B$ with all derivatives through order four bounded by
one, in the physical coordinates of the torus and with
the given spin transitions. Use operator norms on the
differentials for the maximum distance, reducing the
radius by a fixed factor if component norms are used.
Transport signs to each common lift. Take the actual
marked scalar array at the step $s+1\to s$,
$$
         W_s=\mathcal U_s G_{s+1}+\mathcal V_s(G_{s+1}).             \tag{1}
$$
These contributions are at the output roots with the
support records of [connected §1](overlap_division_connected_dec24.md).
In particular the linear term contains the scalar
from $D_{s+1}v_{s+1}$ in collision (9). With the radii
and support weights there,
$$
           |[W_s]_{\ge2}|_s\le K_W r^2 L^{-\gamma s}.                \tag{2}
$$
Indeed apply connected (2) to $H_{s+1}+R_{s+1}$
in the linear part and to all of $G_{s+1}$ in the
nonlinear part. The linear multiplier at degree at
least two is bounded by $C L^{1-2\alpha}$, a fixed
constant here. Use collision (2),(9),(11).

In degree one a current has zero scalar by parity.
For the independent even insertion subtract the
whole degree-one scalar. This is a sum of identity
insertions at individual microscopic arguments.
Indeed it is linear in values of its one profile
on the finite set of descendants. Its coefficients
are obtained by applying (1) to the separate site
values. These evaluations here define the
counterterm at finite cutoff and need no
Lipschitz estimate. They have no spectator
dependence. The subtraction leaves zero in
this degree.

## 2. Local prescription for degree at least two

Consider a scalar entry $W$ of (1) with labels
in source order, $k\ge2$, assigned root $o$ and
recorded support $X$ with $n=n_{b_s}(X)$. Take
$z$ to be the microscopic position in the cell
of $o$ obtained by following a fixed central
child at each finer step. The displacement
from $a_so$ is at most $C a_s$. Write
$$
        D=C_0(1+n)b_s a_s
$$
with a fixed $C_0$ large enough to cover the
support and all descendants about $z$. This
follows by chaining the covering boxes of the
connected support and using the child bound in
tests §1. If $D$ is less than one eighth of
the period, lift about $z$. Otherwise leave
the entry unchanged, with scalar subtraction
zero. In the former case each original
argument $y$ lies in that ball and all short
differences there are unambiguous.

For a profile $f$ let $p_j(f)$ on this lift be
the degree-$j$ Taylor term at $z$. In particular
$p_0(f)(y)=f(z)$ and for $1\le j\le3$ it is
the $j$th differential at $z$ evaluated on $j$
copies of the displacement $y-z$, divided by
$j!$. Use the induced signs on the translates.
Define the subtracted part of this entry by
$$
  W^{\rm loc}(f_1,\ldots,f_k)=
      \sum_{\substack{j_1,\ldots,j_k\ge0,\ j_1+\cdots+j_k\le3\\
                         \mathrm{total\ Taylor\ orders}}}
                 W(p_{j_1}(f_1),\ldots,p_{j_k}(f_k)).                \tag{3}
$$
The order restriction is on the **total**
number of derivatives. Thus (3) evaluates a
finite sum of products of derivatives of the
profiles at the same original site $z$, with
coefficients obtained by testing the scalar on
polynomials in the displacements. The prescription
does not sample an external test away from the
diagonal in the counterterm. On changing the
common lift the spin transitions cancel, since
a scalar has an even number of odd labels.
Every subtraction in (3) vanishes if the supports
of the participating profiles have empty
intersection. Use the exact finite-cutoff scalar
as in §1 for degree one.

Let $c_{W,s}$ be the multilinear norm in tests §1.
For the remainder one has
$$
  |(W-W^{\rm loc})(f_1,\ldots,f_k)|
     \le C(1+k)^4 (1+n)^4 \rho_s^4 c_{W,s}.                          \tag{4}
$$
Here and in §3 absolute value at a specified
tuple uses no source weights. To see (4), use
$\rho_s=L^{-9s/10}\le1$ and $D\le C(1+n)\rho_s$.
The sup plus $\rho_s$ times the Lipschitz
seminorm on the ball is bounded on $p_j$
by $C_j(D^j+\rho_s D^{j-1})$ for $j\ge1$.
The difference of $f$ and its polynomial of
order $j-1$ satisfies the same estimate for
$1\le j\le4$. Indeed the derivative remainder
has order $j-1$ on the ball, by the integral
Taylor formula (by the first derivative
bound for $j=1$). Across distinct lifted copies
the separation is at least three quarters
of the period, which is at least $3/4$.
This changes the bound by only a fixed factor.
Thus each positive order $j$ costs at most
$C(1+n)^j\rho_s^j$. An untouched argument
is an admissible profile. A constant term
has norm at most a fixed constant including
the spin sign. To have cost one for every
such term one can either work in the common
lift or reduce the **physical** radius by
a fixed factor per label. In (4) use the
latter convention, taking every original
profile and its derivatives bounded by $1/4$
before applying the estimate. This factor
is restored in §3 by homogeneity.

Expand the first argument through order
three with its remainder. For each polynomial
term of order $j_1$ expand the second through
order $3-j_1$, and continue in order. Stop a
branch at its first remainder, leaving all
later arguments untouched. The branches
without a remainder are precisely (3).
Each stopped branch has total paid order
four and has at most four positive costs.
There are at most $\binom{k+3}{4}$ such
branches, by recording a weak composition
of four with the last positive position
where it stopped. This proves (4) with
the stated radius convention. If there
is no short lift, $(1+n)\rho_s\ge c>0$
since $D$ is at least one eighth of the
period. The direct norm bound gives (4)
in that case as well.

## 3. The spatial sum

At physical radii $r q_j/8$ with profiles as
in §1 the reduction by four in §2 leaves
$2^{-k}L^{-\alpha k s}$ relative to the radii
in (2). For an evaluated functional let
$\|\cdot\|_{\rm phys}$ be the sum of absolute
ordered coefficients times these physical
radii on their labels. Use the sum of absolute
bounds also before combining the scalar entries.
An entry or its subtraction can contribute
only if the root is within $C(1+n)b_s a_s$
of $B$. For a fixed $n$ this allows at most
$$
         C_B a_s^{-4}(1+n)^4
$$
roots, also when the ball wraps, by tests (1).
The bound follows by enlarging $B$ in physical
coordinates and counting mesh points before
projection onto the torus. For a fixed root and
cover $n$ the sum of the weighted costs in (2)
is at most $e^{-2n}K_W r^2 L^{-\gamma s}$ when
the cover weight is removed. The series of
$(1+n)^8 e^{-2n}$ over positive integer covers
is finite, and $(1+k)^4 2^{-k}$ is bounded.
Using $k\ge2$ gives
$$
 \begin{aligned}
  \|W_s-W_s^{\rm loc}\|_{\rm phys}
    &\le C_B K_W r^2 a_s^{-4}
                   \rho_s^4 L^{-2\alpha s-\gamma s}\\
    &\le C'_B r^2 L^{-11s/25},\\
  \sum_{\substack{d\le s<N\\\mathrm{steps}}}
     \|W_s-W_s^{\rm loc}\|_{\rm phys}
    &\le C'_B r^2\frac{L^{-11d/25}}{1-L^{-11/25}}.                   \tag{5}
 \end{aligned}
$$
Indeed $4-36/10-4/5-1/25=-11/25$.
The constants can depend on $n_0$, and are
independent of the cutoff, number of labels
and period. The use of support in this estimate
is at **each** cover size. A sum over all roots
of an unlocalized uniform bound would reintroduce
the volume.

## 4. Exact finite functional

Take the bare exponential in connected §1
with the coefficients of collision (3),(6).
Multiply it by the scalar
$$
        \exp\left\{-
          \sum_{\substack{0\le s<N\\\mathrm{steps}}}
                                    W_s^{\rm loc}\right\}.          \tag{6}
$$
All the terms on the right have been defined
before the final pairing. At fixed cutoff and
a finite number of labels this is a polynomial
of constant term one. Source-free parameters,
the empty coefficient, the auxiliary conditional
laws and their wave factors are unchanged.
By the connected step and collision (9),(10)
the accumulated scalar in addition to the
vacuum is now exactly the sum of
$W_s-W_s^{\rm loc}$. This identity uses the
exponent **before** taking coefficients.
The extraction of a scalar on a masked term
keeps its missing-mask correction in the
remaining array as in local §2. In particular
(6) does not undo that correction.

At any intermediate level $t$ one may apply
just the factors in (6) for the already
performed steps $s\ge t$. Carry the rest
as explicit pending scalar subtractions.
Then the tested arrays obey collision (11)
and the applied scalar remainder satisfies
(5) with $d=t$. This describes the running
subtracted functional. No bound for the
uncompensated scalar by itself is required
or asserted.

After all steps let $\mathcal Z^{\rm ren}$
be the resulting full integral and
$\mathcal Z$ its empty coefficient. On the
selected real trajectory one obtains
$$
 \left\|\frac{\mathcal Z^{\rm ren}}{\mathcal Z}\right\|_{\rm phys}
 \le \exp\{C''_B r^2+(M+w_0+C K r)V_0\}.                            \tag{7}
$$
For the numerator in units of $e^{u_0}$ use
[small (1)](overlap_division_small_dec24.md)
with the additional arrays at the terminal
level. The operator norms are bounded by
the coefficient costs. The sum of all marked
costs in the log and in the packing is at
most $C V_0 |G_0|_0$, by the assigned roots.
Use the exponential series in the log and
the absolute disjoint-family bound on the
packing as in that proof. The constant $M$
may be enlarged for the unmarked absolute
estimate. Use (5) at $d=0$ for the net
scalar, and [target (2)](overlap_division_target_dec24.md)
for the empty coefficient. This proves (7)
for the selected periods with their onsets
and with a fixed constant at each other
finite period. It includes the original
rank-changing contributions, since there
is no change of the microscopic substitution
on such fields and the only division is by
the integrated vacuum.

In (7) the cutoff has disappeared but $V_0$
has not. The two geometric tails in collision
§3 and (5) control ultraviolet reentry of the
indicated insertions. A uniform local terminal
estimate, the mixed observed-source estimates
and the physical Ward normalization are separate
requirements.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
