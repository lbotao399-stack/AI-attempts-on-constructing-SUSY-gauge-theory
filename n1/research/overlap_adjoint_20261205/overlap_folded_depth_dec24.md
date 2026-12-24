# A finite depth with a uniform remainder below the thermal target

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. C14.1 at C18. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [the sizes and two children (1)–(7)](overlap_folded_scales_dec24.md)
at **e0a467a4f87b4fea2e90a581f49acd372b397175**,
[the triple estimate (6)](overlap_folded_pair_dec24.md)
and [iteration (2)](overlap_folded_iteration_dec24.md).

## 1. Expansion on the auxiliary torus

Take
$$
      \alpha=\frac23+\frac1{10^8},\qquad
      T=\max\{2^i: i\ge0,\ 2^i\le\beta^\alpha\},\qquad n=12000 .
$$
Start with all centered bands (1) of locality at dyadic lengths
through $T$. Subdivide $[0,T^2]$ into $[0,1]$ with $r=1$
and $[r^2/4,r^2]$ for dyadic $2\le r\le T$, ignoring common
endpoints in integration. For each incoming centered family
$G_x$ of length $d$ and each interval $I$ with $k=\max(d,r)$,
form these children, with the factor $\beta^{-1}$ included:
$$
 \begin{array}{c|c|c}
 \text{family}&\text{length}&\text{removed constant per site}\\ \hline
 \beta^{-1}(J_x-J_x(1))& k&\beta^{-1}J_x(1)\\
 \beta^{-1}J_{h,x}\quad(k<h\le T,\ h\ {\rm dyadic})&h&0 .
 \end{array}                                                        \tag{1}
$$
All expressions have their defined signs in scales (4),(6).
Use $p\in[0,1]$ fixed in forming every child, uniformly in
this parameter. Stop after $n$ generations, with the bands at
generation zero. The number of families and intervals is
at most $C\ell^C$ with an absolute, possibly large, exponent.
Depth and all losses of fixed factors in analytic radii are
independent of the cutoff.

We prove three bounds:
$$
 \boxed{\begin{aligned}
 A &\le C\ell^C\beta^{9/50000}
                                &&\text{at every generation},\\
 A_{\rm s}+\big|\beta^{-1}J_x(1)\big|\,k^4
   &\le C\ell^C\beta^{-1/50}
                                &&\text{for every first-type child},\\
 A &\le C\ell^C\beta^{-7/2}      &&\text{at generation }n .
 \end{aligned}}                                                      \tag{2}
$$
Here $A,A_{\rm s}$ are the majorants of scales (1)–(2) for
the indicated output. For every second-type child the second
bound holds with its zero constant, even using $A$.
The removed constant is evaluated on the same auxiliary
torus, where flat links are stationary under $\Phi_t$.

Indeed the two costs in $A$, omitting $C\ell^C$, are
$\beta^{-1}k^{3/2}$ and $\beta^{-1}h/k$, respectively.
The larger bound $\beta^{-1}T^{3/2}$ at every step gives
the first line, since $n(3\alpha/2-1)=9/50000$. One second-type
child gains $\beta^{-1}T$ in place of a factor bounded by
$\beta^{3\alpha/2-1}$, which suffices for its second bound.

## 2. The smooth input and removal of constants

Consider a first-type child at $a=k$. When $r\ge k^{1/50}$
the scalar estimate of scales (4) uses
$$
         (k/r+r^2/k)(1+\sqrt k/r)\le C k^{3/2-1/25}.               \tag{3}
$$
This estimates the value including the constant and applies
at flat links as well. When $r< k^{1/50}$ we have $d=k$.
If the incoming family is a seed, the scalar bound in scales
(1) has no weight, so the cost in (3) is replaced by
$C(k/r+r^2/k)\le C'k$. If it is a second-type child, the same
reasoning applies by scales (7).

Otherwise the incoming family was produced using a first-type
step with length parameter $u\le k$. Suppose first
$u\le k^{49/50}$. At smoothing $a=r$ its bound from that step,
before its factor $\beta^{-1}$, uses
$$
         (k/u+u^2/r)(1+\sqrt k/u)\le C k^{2-1/25}/r .
$$
For this inequality use $r\le k^{1/50}$ in the terms with
a first power of $k$ or $k^{3/2}$. It holds for the removed
constant as well by taking $a=k$. In the proof of the outer
iteration estimate only a scalar bound at smoothing $r$
is needed for the derivative slots at the evolved field.
The current multiplier on that bound at $a=k$ is
$C\ell^C(k/r+r^2/k)\le C'\ell^C k$. Thus the cost over the
two steps is at most $C\ell^C k^{3-1/25}$ before both factors
$\beta^{-1}$.

If $u>k^{49/50}$ use instead
[pair (1)](overlap_folded_pair_dec24.md) at length $k$.
When the family two steps back is at length $k$ this applies
directly to the individual scalar at $x$ with its bound
$A k^{-4}w_k(a)$. The inner constant is killed by the outer
operation. If that earlier family has smaller length then
$u=k$. At each inner time $s$ write the inner integrand
using $G_x\circ\Phi_{s/2}$ as the scalar, with evolution
through $s/2$ as in scales §2. This scalar satisfies the
same bound at length $k$ by scales (3). The pair proof
applies before integration in $s$: its error (3), the four
terms of §3 and the bound on the outer mean all hold
pointwise in the inner time with its interval factor omitted.
For the last assertion use iteration (2) on that integrand
before time integration. Thus $s/2$ comparable to $k^2$
gives the same integrated $C\ell^C k^{29/10}$ cost.
The scalar used at time $s$ is held fixed in every link
derivative. This estimates both the value on smooth inputs
and its new constant.

In all cases the first line of (2) on earlier steps gives
a bound in the second line of (2) at most
$$
 C\ell^C \beta^{9/50000}
         \max\{\beta^{-1} T^{3/2-1/25},
                          \beta^{-2} T^{3-1/25}\}.
$$
Both exponents are less than $-1/50$. Subtraction at the
identity costs a factor at most two. These bounds are needed
even for auxiliary constants because the true velocities
will be supported on field-dependent patches.

## 3. A long consecutive sequence of first-type steps

For any consecutive $j$ first-type steps let $d$ be the
incoming length and $D$ the outgoing length. Work for this
entire string on the domains of the **final** length $D$.
At any smoothing $a\le D$ the initial scalar has bound
$C A d^{-4}w_D(a)$, by restriction to $\min(a,d)$.
Indeed if $a>d$ then $w_d(d)\le2$. Every force uses only
lengths through $D$, as required for the pair estimate.
Since intermediate constants are killed, group consecutive
triples and use iteration (2) for one or two remaining steps.
After subtracting the last constant, the resulting scalar
at each site is bounded by
$$
       C\ell^C A d^{-4}w_D(a)\,
              \beta^{-j}D^{3j/2-\lfloor j/3\rfloor/25}.            \tag{4}
$$
The last constant uses $a=D$. A factor of two per subtraction
would also be harmless at this fixed depth.

We recover the weighted gradient, allowing a single polynomial
loss for the whole string. At an arbitrary input smoothing
length use (4) at smoothing one on a larger domain. Cauchy in
one translated bond costs $C\ell^C\sqrt D$, as this one bond
meets any tested segment at most once and its differences
are bounded by fixed shifts. The factor $w_D(1)$ costs at
most $2\sqrt D$. Summing over anchors within $D\ell^4$
of the bond costs $C\ell^{16}D^4$, with the exterior negligible
by [locality (2)](overlap_folded_locality_dec24.md).
Restoring the factor $D^3$ for the size in scales (1) gives
an outgoing majorant for both estimates at most
$$
                 C\ell^C A D^8\beta^{-j}
                         D^{3j/2-\lfloor j/3\rfloor/25}.            \tag{5}
$$
Here $d^{-4}\le1$ was dropped. This use of the scalar
estimate does not charge $D^8$ for every triple.

If a history of length $n$ has at least twelve second-type
steps, the first estimates of §1 bound its $A$ by
$C\ell^C\beta^{9/50000+12(\alpha-1)}$. Otherwise it has
at most twelve consecutive strings of first-type steps
including possibly empty end strings, with at least $11989$
steps between them. One has $j\ge1000$. Apply (5) to that
one string and the bounds of §1 elsewhere. The exponent
$8+3j/2-\lfloor j/3\rfloor/25$ is positive, so $D$ may
be replaced by $T$ in the full power in (5). The resulting
majorant is at most
$$
                   C\ell^C\beta^{9/50000+\alpha(8-333/25)} .
$$
The two exponents are respectively
$-99995497/25000000$ and $-26598650399/7500000000$.
Each is less than $-7/2$. This proves (2).

## 4. A terminal heat value

For every family, including the seeds, on the length-$T$
segment domain at smoothing one and smaller parameter
$q_0$ with $q_0\sqrt T\,\ell^P$ sufficiently small,
$$
                 |G_x(\Phi_{T^2}U)|\le C\ell^C q_0^2/T^3 .         \tag{6}
$$
Use scales (3) on the full radial disk at length $T$ with
$A_{\rm s}\le C\ell^C$ from (2) and the seed estimate.
Subtracting constants has made every family centered.
The zero linear term gives the gain $C\ell^{2P}q_0^2 T$.
For $q_0=C\ell^{D_1}/\sqrt\beta$, $D_1$ fixed, this yields
$C\ell^C\beta^{-3-3/10^8}$ per site. This calculation still
requires implementing the velocities and all density derivatives
on the original domain of integration.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
