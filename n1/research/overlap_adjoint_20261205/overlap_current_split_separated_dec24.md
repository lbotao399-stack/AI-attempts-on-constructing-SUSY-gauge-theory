# Isolating the remaining propagation in a common normalized hierarchy

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14.2, C18, D01.2 and E13.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use both rows of [filter (2)–(4)](overlap_current_split_filter_dec24.md),
[jets §3](overlap_current_split_jets_dec24.md) and the
[undivided norm](overlap_current_split_saturation_dec24.md)
at **e163dbe3c87a60f69caaffce0955935cab239d4b**.
All periods have $i\ge j+c_0$ with the stated physical
lift. All masses in $[0,1]$ are allowed unless specified.
A current tag always carries the original power
$a^{1/2}/g$ at the fine site. No pair is multiplied
by $a^3$ here.

## 1. Two distinct remaining terms

Use subscripts $\tau,\lambda$ on $K,P$ for the Taylor
and separated choices respectively, with
$$
                 \Lambda=2a\beta\ell^2,\qquad
                 \lambda=a\sqrt\beta\,\ell^{3/2}.
$$
Define the quadratic $W=Q(P_\lambda)-J(P_\tau)$
on current–current and current–ordinary tags, with the
fine endpoints and signs of jets §1. Also put
$E_\lambda=Q(K_\lambda)-Q(P_\lambda)$.
With the low polynomial of filter (4) for the second
choice we have the exact identity
$$
    \boxed{\displaystyle
     \mathcal Z_{\rm ext}
           =e^{E_\lambda}\,e^W\,\mathcal Z_{{\rm low},\lambda}.}     \tag{1}
$$
This follows by multiplying even exterior factors on
the complete undivided polynomial. All gauge observations,
equation replacements and prescribed noise terms are
retained. The two factors after $e^{E_\lambda}$ have
different roles.

* $W$ has physical gauge and endpoint range at most
  $C/\ell$ before inserting the specified columns. It
  contains the part between the two cuts including its
  Taylor terms. No small bound on its entries is asserted.
* For $m>0$ in $\mathcal Z_{{\rm low},\lambda}/p_m$ the
  only fine contractions involving a current and another
  nonequation tag use
  $$
       b_\lambda(M)D_m^{-1}C^{-1},\qquad
       b_\lambda(x)=e^{-x^2/\lambda^2}\chi(x/\Lambda).
  $$
  In particular every such contraction uses $|D|<\Lambda$.
  At mass zero the same removal of higher slots holds in
  the undivided expansion. The argument of
  [saturation §2](overlap_current_split_saturation_dec24.md)
  selects all required exact kernel pairs before removing
  any denominator, and $b_\lambda(0)=1$. Unrestricted
  ordinary pairs and equation contacts remain as before.

Use no marks in (1), or keep marks only on the
ordinary–ordinary block on $|D|\ge\Lambda$ by the
separate high marking exponential of saturation §2.
A common low marking of the singular kernel at zero
is possible by the same exterior calculation. One
cannot assign resolved marks to every entry of the
removed propagator and infer small variation from a
bound after summing them.

For every fixed $B>0$ the sum of weighted coefficient
suprema of $e^{\pm E_\lambda}-1$ is at most $C_{B,R}a^B$.
Indeed filter (3) and the absolute row bound of jets §3
give this on a single pair even after the current powers.
For the additional fine spectator tails on unrestricted
widths use the same $C a^2$ pointwise bound there.
Summing the radii and exponentiating proves the claim.
Consequently for any common exterior multiplier $Y$,
$$
 \boxed{\begin{aligned}
 \mathcal N_m\big(Y(\mathcal Z_{\rm ext}
                         -e^W\mathcal Z_{{\rm low},\lambda})\big)
 \le C_{B,R}a^B \min\big(
       \mathcal N_m(Y\mathcal Z_{\rm ext}),
       \mathcal N_m(Y e^W\mathcal Z_{{\rm low},\lambda})\big).
 \end{aligned}}                                                      \tag{2}
$$
There is no upper period condition or exceptional set
in this comparison. In particular for an extension with
$Q(P_\lambda)$ itself instead of $J(P_\tau)$,
$W$ drops out identically. That prescription removes
the **entire** shrinking-range kernel on current pairs
and mixed pairs. It has not been identified with
a third- and first-order contact prescription for the
intermediate portion on a critical trajectory.

## 2. Physical separation without a redefinition of the product

Require a positive fixed physical distance between
the support of each current and those of all other
currents and all ordinary fine columns. For a
retained ordinary tag require this on the actual
support after applying the fine row map. Transport
paths themselves may intersect. Then $W,J(P_\tau)$
and $Q(P_\lambda)$ all vanish on the indicated tests
eventually, by the support of the test derivatives
and the ranges in filter (3). Equations require no
separation in this assertion since their contacts
were preserved. For the unmodified polynomial
$\mathcal Z$,
$$
      \mathcal Z=e^{E_\lambda}\mathcal Z_{{\rm low},\lambda},
            \qquad \text{on these separated tests}.                \tag{3}
$$
Thus (2) applies with $\mathcal Z$ and
$\mathcal Z_{{\rm low},\lambda}$ alone, also on the
singular strata. This is a relative, two-sided
bound even if neither absolute norm is known to be
uniform there.

For each fixed degree $d$, $B_0>0$, and
$e^{-B_0\beta}\le m\le1$, one has the absolute bound
$$
       \boxed{\displaystyle
       \left\|\frac{(\mathcal Z-\mathcal Z_{{\rm low},\lambda})_S}
                         {p_m}\right\|_{L^p(\mathbb P_m)}
          \le C_{B,B_0,d,p} a^B,\qquad |S|\le d,}                  \tag{4}
$$
for every fixed $B>0$ and finite $p\ge1$. The bound
holds even if the tests are merely bounded on the given
current supports. To verify (4), each coefficient of the
low exponential in (3) is a finite sum of products of at
most $d/2$ entries. Each entry costs at most
$C a^{-3}m^{-1}$ times a product of two original counting
norms, plus the bounded noise terms. The counting norms
for local tags are at most $C\sqrt\beta$. For every
prescribed sum of root columns of
[roots §1](overlap_joint_roots_dec24.md) their $L^{dp}$
norms are at most $C\sqrt{1+dp}$ by the proof in roots §3,
valid at any mass by gauge invariance. Thus Hölder
gives a fixed power of $1/a$ on every term, even with
unrestricted ambient volume. At least one entry from
$E_\lambda$ occurs in the difference, paying every
power of $a$ by §1. In particular (4) applies to
$m=a/\sqrt\ell$ and controls the error against any
bounded fine gauge observation before projection.

For a joint smooth test on finitely many compact fine
positions separated as above, cover its support by
finitely many product boxes with the same separation
at a smaller fixed distance. Use a smooth partition
and Fourier series on larger boxes with separate
compact cutoffs in every argument. For ordinary tags
with position-dependent profiles use unit supremum
profiles of the indicated types or deterministic
unit-norm fine columns multiplied by the Fourier
phases. These multiplications preserve the pointwise
and root bounds. Applying $(1-\Delta)^3$ in each
four-dimensional argument pays a summable Fourier
weight. Thus for $d$ such labels one may take the
error in (4) times the $C^{6d}$ norm on the fixed
support. Equations can also be included with their
given contact factors. Here the argument of each
test is its own fine position.

If $m\ge\Lambda$, the remaining multiplier vanishes.
So, when the equation columns too are disjoint from
the currents, every separated coefficient containing
a current is smaller than every power of $a$ on
that interval. For $m<\Lambda$ the low terms in
(3) remain. The threshold $\Lambda/a=2\beta\ell^2$
in physical units grows. Equation (4) does not replace
it by a fixed physical energy cutoff.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
