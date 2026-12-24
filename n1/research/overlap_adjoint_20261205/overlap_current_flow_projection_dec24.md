# Two powers of the height on the low projection of the original clover

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14.2, D01.2 and E13.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [the thermal data](overlap_current_flow_target_dec24.md)
and [the counts (1)–(5)](overlap_current_flow_tiles_dec24.md)
through **d436ed493309765ea419d605e4745a78bdd5e591**.
Take $v(x)=a^2 f(ax)\otimes F_p(x)/g$ for a fixed positive
plane $p$ and $\Pi_t=\mathbf1_{\{|D|\le t\}}$.
For each fixed $1\le u<\infty$, uniformly over $0\le t\le1$,
$0\le m\le1$, $N=32\cdot3^i$, $i\ge j+c_0$,
$$
 \boxed{\displaystyle
   \left\|\ \|\Pi_t v\|_2\ \right\|_{L^u(\mathbb P_m)}
       \le C_u \ell^C \max(t^2,\beta^{-1})\|f\|_{C^1}.}            \tag{1}
$$
The exponent on $\ell$ can be chosen independently of $u$.
The same bound holds for fixed sums with the spin matrices
of [the actual currents](overlap_clover_current_dec23.md).
All insertions are on the initial links. The spectral
projection includes exact zero modes. Equation (1) for
$m=0$ uses the probability with density $p_0/Z_0$ relative
to the original gauge product.

## 1. Counting the exceptional readings

Normalize the test norm to one. Use a tile with the fixed
margin of the target. Let $Q'$ be an intermediate physical
box containing the support with margin and itself at positive
physical distance from the tile boundary. Define
$$
 H_h=(1+h^2 A^2)^{-3},\qquad v_h=H_h v
$$
for dyadic $1\le h\le\sqrt\beta$. We will prove simultaneously
outside an event of probability at most $C_M\beta^{-M}$
for every fixed $M$ that
$$
                       \|v_h\|_2\le C\ell^C h^{-2}.                 \tag{2}
$$
Indeed $H_h$ is a contraction, with exponential decay
across sets at scale $h$. To see the latter, conjugate
each of its six factors $h^{-1}(A\pm\mathrm i/h)^{-1}$
by multiplication by the exponential of $c/h$ times a
real 1-Lipschitz function. The fixed Wilson contour bound
of [local bands §1](overlap_folded_bands_dec24.md) gives
a change of $A$ in norm at most $C c/h$. Choose $c$
small. The conjugated factors have uniformly bounded norm.
Using the distance to the support, the norm outside $Q'$
is therefore at most $C e^{-c'/(ah)}\|v\|_2$.
Throughout, $\|v\|_2\le C\sqrt\beta$ deterministically
by bounded clovers and the fixed physical support.
Use the same estimate for negligible tails.

Impose counts (5) of the cited proof with the arrays
$f(ax)$ on the relevant lifts, including all inner sites.
The differences of the arrays are bounded by $C a\le C/h$.
For each specification with scale $R$ the sites in failing
inner cubes in $Q'$ have total weight at most
$$
     a^4\#\{\text{such sites}\}
         \le C\ell^C \beta^{-3-\eta}R^4,\qquad \eta=1/10^8 .       \tag{3}
$$
The same bound holds on enlargement by $R\ell^4$ in
graph distance since $D_0\ge R\ell^8$ and $an$ is fixed.
By [the initial comparison §3](overlap_current_flow_patch_dec24.md)
the actual $|v_h(x)|/a^2$ is at most $C\ell^C R^{-3/2}$
where the $h,R$ test passes. Use $q/g=C_0\ell^{32}/2$.
The same comparison holds up to $u_B=2$ in the rectangle
ratios, since the comparison of kernels needs only the
two Wilson gaps. For the deterministic estimate on a
rectangle-passing cube use [resolvent (4)](overlap_current_flow_resolvent_dec24.md)
on the domain with the corresponding constant enlargement.

Restrict first to the sites passing the rectangle test
at $R=h$, with no condition on the other rectangles.
For $h\ge2$ distinguish the following possibilities.

* Where the final reading at $R=h^{4/3}$ passes, the
  contribution to $\|v_h\|_2^2$ is at most $C\ell^C h^{-4}$.
* If the first reading at $R=h$ fails, the deterministic
  bound on $|v_h(x)|/a^2$ is $C\ell^C/h$. Thus (3) bounds
  this contribution by $C\ell^C\beta^{-3-\eta}h^2$.
* In the remaining case use the largest passing reading
  at $R<h^{4/3}$. The next length is at most $2R$ and
  fails. Sum (3) at that next length times the squared
  bound at $R$, to obtain at most
  $$
       C\ell^C\beta^{-3-\eta}
           \sum_{\substack{R<h^{4/3}\\{\rm tested\ lengths}}} R
                     \le C'\ell^{C'}\beta^{-3-\eta}h^{4/3}.
  $$

These cases give an upper bound even if the first two
sets overlap. Both error terms are at most $C\ell^C h^{-4}$
by $h\le\sqrt\beta$. For $h=1$ use the deterministic
rectangle-passing estimate $C\ell^C$ directly.

## 2. The failed rectangles

Let $E_d$ be the union of the inner cubes failing the
rectangle test at $R=d$ for dyadic $d\le h$, using cubes
inside the tile as in counts (5). Use only their sites
in $Q'$ to start the argument. For $d\ge2$, the exact
multiplier taking $v_{d/2}$ to $v_d$ is
$$
   H_d H_{d/2}^{-1}
    =\left(\tfrac14+\tfrac34(1+d^2 A^2)^{-1}\right)^3 .             \tag{4}
$$
This is a norm contraction with the same conjugated
bound as $H_d$, by the two inverse factors and the
binomial formula. Write $E_d^+$ for the $d\ell^4$
neighborhood of $E_d\cap Q'$. The distance test and
the contraction give
$$
 \|\mathbf1_{E_d\cap Q'}v_d\|_2
        \le \|\mathbf1_{E_d^+}v_{d/2}\|_2+
                             C e^{-c\ell^4}\sqrt\beta .
$$
The portion outside $Q'$ is negligible by the support
estimate. Inside $Q'$ and outside $E_{d/2}$ the
deterministic rectangle-passing estimate at $d/2$
costs $C\ell^C/d$ in units of $a^2$. Apply (3) on
$E_d^+$, without requiring any relation between the
two tilings. We obtain
$$
 \|\mathbf1_{E_d\cap Q'}v_d\|_2
  \le \|\mathbf1_{E_{d/2}\cap Q'}v_{d/2}\|_2+
       C\ell^C\beta^{-(3+\eta)/2}d+C_M\beta^{-M}.
$$
At $d=1$ the absolute row sum of $H_1$ is bounded on
the whole support by the unit-length exponential bound.
Thus $|v_1(x)|/a^2\le C\sqrt\beta$, and (3) gives
$C\ell^C\beta^{-1-\eta/2}$ for this last restricted norm.
Summing over the dyadic lengths bounds the original
failed-rectangle norm by
$$
       C\ell^C(\beta^{-1-\eta/2}+\beta^{-(3+\eta)/2}h)
                         \le C'\ell^{C'} h^{-2}.
$$
The summation uses norm one for the adjacent-scale
multiplier, without multiplying a constant at every step.
Together with §1 this proves (2).

Finally take the largest dyadic $h\le\min(\sqrt\beta,1/t)$,
with just the first constraint at zero. On the spectral
range of $\Pi_t$ the multiplier $H_h$ is at least $1/8$.
Hence $\|\Pi_t v\|_2\le8\|v_h\|_2$ by normality.
On the exceptional event use $C\sqrt\beta$ and choose
$M>2u$ in the probability estimate. This proves (1).
In particular at $t<\beta^{-1/2}$ this method alone
gives a bound by the **fixed** lower height, not a
further decay in $t$.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
