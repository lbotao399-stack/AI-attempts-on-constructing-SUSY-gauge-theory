# The physical mass comparison with one remaining probability

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap C14.1 at C18 and D01.
Li Botao, operator. OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use the [original integral](overlap_thermal_flow_target_dec24.md),
[flow (2)–(7)](overlap_thermal_flow_heat_dec24.md) and
[band (1)–(5)](overlap_thermal_flow_bands_dec24.md) through
**b918df3569135e3b047871237b2fdbc6ffbcfa49**.
Keep $e^{-B\beta}\le m\le e^{-b_0\beta}$, $B>b_0>0$,
$v=e^{-b_0\beta/2}$ and $\ell=1+\log\beta$.
Let $h$ be the largest dyadic length at most $\beta^{19/25}$.
Use the auxiliary height $s=1/h$ independently of both masses.
For $x\ge0$ and $y>0$ set
$$
 b_y(x)=\frac{y^2}{x^2+y^2},\qquad
 f_y(x)=\frac14\left(\log(x^2+y^2)-b_y(x)-\frac{b_y(x)^2}{2}\right).
$$
Define the finite scalar $F_y=\operatorname{Tr} f_y(|D|)$ and
the auxiliary probability
$$
        d\nu_s=\frac{\exp F_s\,d\mu_\beta}
                         {\int\exp F_s\,d\mu_\beta}.
$$
Use precisely the event $\mathcal G$ of
[segment averages §1](overlap_path_frames_dec20.md) and its
small fixed $\delta$ from [floor (1)](overlap_path_floor_dec20.md).
Thus $r$ is the largest ternary power through $\delta\beta/\ell^2$.
For all sufficiently large $\beta$,
$$
 \boxed{\displaystyle
 0\le\frac1V\log\frac{Z_v}{Z_m}
 \le \frac1V\log\frac1{\nu_s(\mathcal G)}
                  +C\ell\,\beta^{-76/25}.}                         \tag{1}
$$
In particular a bound $-\log\nu_s(\mathcal G)\le CV\beta^{-3-\epsilon}$
at any fixed $\epsilon>0$ would suffice for
[the original physical test](overlap_thermal_flow_target_dec24.md).
The probability concerns a polynomial height and an event fixed
without inspecting the Dirac eigenvectors.

## 1. Upper and lower integrals

The exact scalar derivatives are
$$
 y\partial_y f_y(x)=b_y(x)^3/2,\qquad
 \partial_{x^2} f_y(x)=\frac{1+b_y(x)+b_y(x)^2}{4(x^2+y^2)}.
                                                                    \tag{2}
$$
In particular the contribution from a dyadic interval of heights
$[1/h,2/h]$ is the integral of the [band in (5)](overlap_thermal_flow_bands_dec24.md)
against $dy/(2y)$. Its sign is positive, also on a single
diagonal block against nonnegative site weights. At $x>0$
the limit of $f_y(x)$ at zero height is $\log(x^2)/4$.
Thus, on every admitted field and for $0\le x\le1$,
$$
 \tfrac14\log\big(v^2+(1-v^2)x^2\big)
   \le f_s\!\left(\sqrt{x^2+v^2}\right)
   \le f_s(x)+3v^2/(4s^2).
$$
Summing over $12V$ complex singular slots gives
$Z_v\le e^{9Vv^2/s^2}\int e^{F_s}d\mu_\beta$, including the kernel.

On $\mathcal G$ let $u=1/(8r)<s$. The
[form count (5)](overlap_path_form_dec20.md) at length $r$
bounds the number through $z$ by $CV(z+1/r)^4$. For $x\le s$
the upper difference $f_s(x)-\tfrac14\log\max(x^2,u^2)$
is bounded by $\tfrac14\log(2s^2/u^2)$. For $x>s$,
integration of (2) from zero gives at most $(s/x)^6/12$.
The first part costs $CVs^4\ell$, the second at most
$$
 CVs^4\sum_{\substack{j\ge0\\{\rm doubling\ bands}}}
                     2^{4(j+1)}2^{-6j}\le C'Vs^4 .
$$
Hence $F_s\le\log C_0(u)+CVs^4\ell$ on $\mathcal G$,
where $C_0(u)$ floors every singular value before the half
product. Applying floor (1) gives
$$
 \nu_s(\mathcal G)\int e^{F_s}\,d\mu_\beta
       \le \exp(CV\ell(s^4+r^{-4}))Z_0
       \le \exp(C'V\ell s^4)Z_m .
$$
Here $Z_0>0$ follows also from the free thermal field and
continuity on its open neighborhood. Monotonicity in mass is
slotwise. Combining the two integrals proves (1).

## 2. The end of the Wilson flow for the same scalar

Set $R=\beta^{7/10}$ and write $W_s(U)=F_s(U)-F_s(1)$.
On $\mathcal G$ the [logarithm bound (3)](overlap_path_frames_dec20.md)
gives the segment test of the flow through $R$, and of the band
through $h$, with $q=C\ell^{10}/\sqrt\beta$. In particular
$q\sqrt h\,\ell$ tends to zero. With the original product metric
and $\Phi_\tau$ the negative gradient flow of $E_{\rm tot}$, put
$$
       \mathcal V_s=\nabla\int_0^{R^2} W_s(\Phi_\tau U)\,d\tau .
$$
At these fields,
$$
 \boxed{\displaystyle
 V^{-1}|W_s(U)-\mathcal V_s E_{\rm tot}(U)|
       \le C\ell^{22}\beta^{-31/10}.}                               \tag{3}
$$
Indeed the semigroup identity in flow (7) leaves $W_s(\Phi_{R^2}U)$.
At this endpoint the framed link logarithms are bounded by
$Cq/\sqrt R$ by flow (2). The Wilson contour inverse identity
therefore bounds the change from $A_{\rm f}$ by $Cq/\sqrt R$
in operator norm. This is $o(s)$ since $1/2+7/20>19/25$.
For the ordinary logarithm at this very
height [flow (6)](overlap_thermal_flow_heat_dec24.md) gives
$C\ell^2(V^{-1}+q^2/R^3)$ per site. It remains to compare
the two subtractions at the endpoint and at identity.

At height $y=s$ put $J=A-A_{\rm f}$ in the endpoint frame.
Its norm is at most $Cq/\sqrt R$. Expand each of $B_y$ and
$B_y^2$ in free resolvents $G_{\pm,\rm f}=(A_{\rm f}\mp\mathrm i y)^{-1}$
with insertions $-J$. For $B_y^j$, $j=1,2$, the initial product
has $2j$ factors and scalar $y^{2j}$. In the single insertion
term the part linear in the link logarithms has zero color trace.
The remainder of $J$ is bounded by $Cq^2/R$ by the same fixed
contour expansion. The normalized trace of three free inverse
moduli is bounded by $C$, and that of four by $C\ell$,
by summing the free count over doubling bands. Additional inverse
factors cost $1/y$ each. Thus the one-insertion term per site
costs at most $C y^2 q^2/R$ for either $j$ (use the three
moduli and bound the others by $1/y$). At $n\ge2$ insertions
use Schatten Hölder on four free inverses and operator norms on
all other factors. The cost per site is bounded by
$$
 C(n+3)^3\ell\,y^2(q^2/R)
                    \big(C' q/(y\sqrt R)\big)^{n-2}.
$$
The number of placements is at most $(n+3)^3$.
The ratio tends to zero. Consequently the two subtractions
together cost at most $C\ell q^2/R^3$ per site. Here $s\le 1/R$ for
all sufficiently large $\beta$. This proves (3).

The pure probability lower bound in segment averages is for
$\mathbb P_{\rm g}$. The tilted probability in (1) still needs
control. Identity (3) by itself does not bound the Haar divergence,
the variation of the smooth collar or the contribution of rejected
regions in the normalized integral.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
