# A single-link derivative for a regularized spectral band

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap C14.1 at C18 and D01.
Li Botao, operator. OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [the thermal matrix and measure](overlap_thermal_flow_target_dec24.md)
and [the segment test (1)](overlap_thermal_flow_heat_dec24.md)
through **09d976f59f51d085c55f399949ee30795fea0a6e**.
Use $A=\Gamma D$ at zero mass, $A_{\rm f}$ at identity links,
$\ell=1+\log\beta$ and the counting norms on the spinors.

## 1. A product of two resolvents

Let $1\le h\le\beta^{4/5}$ be dyadic, $1/h\le t\le2/h$.
In one periodic frame assume $U_e=\exp X_e$ with
$$
 \left|\sum_{e\in I\ {\rm bonds}} X_e\right|\le q\sqrt{|I|},
 \qquad 1\le |I|\le h,\qquad q\sqrt h\,\ell\le c
 \tag{1}
$$
for each consecutive axial segment, with sufficiently small fixed $c$.
Use either sign in $G_\pm=(A\mp\mathrm i t)^{-1}$.
With subscripts indicating operator norms between site spaces,
for any two sign choices we have
$$
 \boxed{\begin{aligned}
 \|G_\pm\|_{2\to2}+\|G_\pm\|_{\infty\to\infty}
                          &\le C h\ell,\\
 \|G_\pm G_\pm\|_{2\to\infty}
      +\|G_\pm G_\pm\|_{1\to2}&\le C\ell .
 \end{aligned}}                                                   \tag{2}
$$
The proof works also for complex logarithms satisfying (1), with
inverse reverse links, the adjoint representation continued by
conjugation with the inverse and the fixed Wilson sign contour of
[the form estimate §2](overlap_path_form_dec20.md).

Take a smooth dyadic partition of unity in centered momentum at
lengths $L=1,2,\ldots,h$ in powers of two. Use a smooth cutoff
equal to one for $|p|\le1/2$ and zero for $|p|\ge1$, dilate by
successive lengths and take differences, with the last ball kept
and the first complement extended periodically. At $h=1$ take
identity. Denote the terms by $P_L$, and by $\widetilde P_L$
slightly larger smooth cutoffs equal to one on their supports.
Except on the last ball $|p|$ lies between fixed positive
multiples of $1/L$. For $p$ in the first complement the same
bounds hold with $L=1$.

For $j=1,2$, the block of $j$ free resolvents at $L$, with signs
arbitrary, has norms $2\to2$ and $\infty\to\infty$ at most $C L^j$,
and $2\to\infty$ at most $C L^{j-2}$. The estimates also hold at
$j=0$ for the cutoffs. Indeed the free symbol and inverse bound
of [thermal count §2](../joint65_20261211/thermal_mass_response_dec12.md)
give momentum derivatives of order $k\le6$ bounded by $C_k L^{j+k}$.
Integration by parts on the momentum torus gives a kernel bound
$C L^{j-4}(1+|x|/L)^{-6}$ before periodization. Periodization
with the antiperiodic signs preserves the one-norm bound.
The row two-norm follows directly by Parseval using at most
$CV/L^4$ momenta. One unit spatial or temporal difference on a
cutoff gains $C/L$ in the one-norm by the same symbol argument.

Write $E=A-A_{\rm f}$. With enlarged cutoffs on its two sides,
$$
 \|\widetilde P_L E\widetilde P_M\|_{p\to p}
          \le C q/\sqrt{\min(L,M)},\qquad p=2,\infty,1 .            \tag{3}
$$
For a single multiplication by the linearized outgoing hop
telescope its axial means as in [form (1)](overlap_path_form_dec20.md)
through $d=\min(L,M)$. At length $b<d$ the difference of the two
means is half the difference with its conjugate by a shift of
$b$ sites. Expand this last difference on the two sides.
The cutoff difference bounds give $C(b/d)q/\sqrt b$,
and the final mean costs $Cq/\sqrt d$. Spin signs cancel in
the conjugation. This also handles a shifted reverse hop.
The free Wilson contour inverses commute with the scalar cutoffs
and have bounded kernel one-norm by smoothness on the fixed
contour. For the perturbed inverse the same norm bounds in all
three spaces follow from a Neumann series with hopping error
$Cq$. The hop remainder and the terms with two or more errors
therefore cost $Cq^2\le Cq/\sqrt d$. This proves (3).

Expand each inverse in free inverses and $-E$. With $n$
insertions the product of two inverses has $n+1$ choices of
the place $j$ where consecutive free inverses meet. Use one
length at that meeting, with both free inverses on the same
block. Write $L_0,\ldots,L_n$ for the free block lengths from
left to right and $d=\max_i L_i$. Insert enlarged cutoffs on
the two sides of each $E$. On the left of one block of length
$d$ use the infinity norm, on its right the two-norm and at
that block the $2\to\infty$ estimate. The bound is
$$
 C^{n+1}q^n\,\frac{L_j}{d^2}\,
 \frac{\prod_{i=0}^{n} L_i}
      {\prod_{i=0}^{n-1}\sqrt{\min(L_i,L_{i+1})}}
 \le C^{n+1}(q\sqrt d)^n
                  \frac{L_j\sqrt{L_0L_n}}{d^2}.                    \tag{4}
$$
In fact the fraction of products equals
$\sqrt{L_0 L_n}\prod_{i=0}^{n-1}\sqrt{\max(L_i,L_{i+1})}$.
For a single inverse in a fixed norm omit $L_j/d^2$,
giving at most $C^{n+1}(q\sqrt h)^n h$. Sum over at most
$(C\ell)^{n+1}$ lists using (1). The same estimates for
adjointed factors give the dual norm in (2). These series do
invert the matrices. For example the $n$th term of the single
inverse series tends to zero geometrically, and multiplication
by the free inverse's inverse recovers the usual powers of
the Neumann matrix. No assertion that $qh$ is small was used.

## 2. The diagonal and one differentiated link

Write $B_t=t^2/(A^2+t^2)$, and let $\phi$ multiply by arbitrary
site weights of modulus at most one on a set of $M$ sites and
zero elsewhere. In a single link direction of norm one in the
frame of (1), with a dot for differentiation, we have
$$
 \boxed{\begin{aligned}
 |\operatorname{Tr}(\phi B_t^3)|&\le C\ell^C M h^{-4},\\
 \left|\left.\partial_s\operatorname{Tr}
           (\phi B_t(U(s))^3)\right|_{s=0}\right|
                         &\le C\ell^C h^{-3}.
 \end{aligned}}                                                    \tag{5}
$$
The site weights are fixed in this derivative. Write $B_t^3$
as $t^6$ times the ordered product of six resolvents, three
of each sign. A product of $j\ge4$ such factors has individual
blocks bounded by $C_j\ell^{C_j}h^{j-4}$ by using (2) at
each end and the two-norm in the middle. This gives the first
line. A differentiated inverse inserts $-G_\pm\dot A G_\pm$.
After cycling to $\dot A$ there are seven resolvents split by
$\phi$ into two nonempty groups. If each has at least two
factors the same end bounds give $C\ell^C h^3$ before $t^6$.
If there is a single factor on the left, its row one-norm
is at most $C h\ell$ and each block of the six on the right
costs $C\ell^C h^2$. A single factor on the right uses the
column bound proved above. Finally $\dot A$ has sum of block
norms at most $C$, by the Wilson contour with one varied hop
in each orientation between inverses of bounded row and column
one-norms. This proves (5).

For $M\le C h^4$ the free-subtracted first reading improves to
$C\ell^C h q^2$ on (1), reducing $c$ by a fixed factor if
needed. Scale all the logarithms by one complex variable $z$
and use (5) through radius $c/(q\sqrt h\,\ell)$.
The linear coefficient vanishes by simultaneous color conjugation,
since the adjoint Lie algebra has no invariant linear functional.
Cauchy's estimate gives the claim, including $q=0$ by identity.
This estimate is local in spectral height and assumes the
stated segment bounds.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
