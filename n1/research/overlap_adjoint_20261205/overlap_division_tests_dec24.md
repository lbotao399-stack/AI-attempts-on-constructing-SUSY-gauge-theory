# A scale of physical test functions and diagonal lifts on the original sites

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap C17.
Li Botao, operator. OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [inverse (1)–(7)](overlap_division_inverse_dec24.md)
through **95dc9b7700159d982154cd9c4874ae1ebbd8605d**.
The blocking of two currents produces even insertions.
We need to invert a reading on **constant** tests
while placing the resulting pair at coincident
**microscopic** arguments. An average of coefficients
times a product evaluated at a displaced coarse
point would in general be different.

## 1. Test norm at one resolution

Use
$$
        \nu=9/10,\qquad \rho_s=L^{-\nu s},\qquad
        a_s=1/(n_0L^s),\qquad b_s=b(x_s).
$$
The tests at this stage use the physical length
unit of [trajectory §1](overlap_occupied_trajectory_dec24.md),
blob **861e6c03a5bd8857304e336f339076d1115f7b58**.
Each exterior tag has a scalar profile, a fixed
spin or pair direction and the corresponding
spin transition. For ordinary even bilinear
sources allow independent commuting labels of
square zero. They may also be obtained as the
multilinear coefficients on distinct copies.
Use scalar tests of supremum at most one and
Lipschitz constant at most $\rho_s^{-1}$ in the
physical maximum distance. A spin test is
viewed on the time double cover with opposite
values on the two sheets. Distances of points
on a common short lift are the lifted distances.
For complex tests one may use the maximum of
the bounds on the two real components, with
the usual absolute value for coefficients.
Changing between these conventions costs at
most two per argument. Below use modulus in
the test bounds.

At an entry with support $X$ and assignment
of its external labels, their original argument
sites belong to the microscopic cells below
$X$. More generally we collect sums over those
arguments as multilinear functions of the
profiles, retaining the support and the
exterior monomial. A microscopic cell here
means all finest descendants of the specified
site in the hierarchy. Its physical diameter
is bounded by $C a_s$ since the parent offsets
are bounded by $C L$ in child units. On passing
to a coarser level the parent support contains
the parents of every site in $X$. Each term
therefore continues to have this support
property, including terms created by a
merger, or after a mask or anchor change.

For each coefficient use the multilinear norm
on the test values in these cells in addition
to the old slot weights and six regular
derivative tests or the exceptional value
test. We may allow all values satisfying
the supremum and pairwise Lipschitz bounds
on those sites and their translates with
the stated signs. Only values are needed.
Thus restricting a tested tuple to a smaller
support is contractive. Products on distinct
labels have the product bound. Take the
test supremum **inside** the entry and
monomial sums, but after the sum on original
positions already collected in that entry.
No estimate below takes absolute values
of a centered difference before evaluating
its two test arguments. The same norm applies
to the scalars before they are extracted.

Let $n=n_{b_s}(X)$. The diameter on a short
lift including the descendants is at most
$C(1+n)b_s a_s$. We use repeatedly
$$
     b_s a_s\le C\rho_s,\qquad
     \frac{b_{s+1}a_{s+1}}{\rho_s}\le C L^{-\nu},\qquad
     b_s a_s\le C L^{-19s/20}.                                    \tag{1}
$$
In fact $b_s\le C b_0(1+s)^2$ after $x$ is
large at fixed $L$, and $b_0/n_0$ is bounded
by a fixed constant. The polynomial in $s$
is paid by $L^{s/20}$. On any short support
of the input at $s+1$ write a profile as its
value at the input root on the common lift plus
the difference. Adjoin this point to the
tested sites if necessary, including the root
itself in the support. On tests at resolution
$s$ the difference has input test norm at most
$$
                         C(1+n)L^{-\nu} .                           \tag{2}
$$
Its supremum uses (1) and its Lipschitz bound
uses $\rho_{s+1}/\rho_s$. A constant on a
short lift is a valid local test up to a
fixed constant, including the sign across
the seam. Indeed the distinct signed copies
are separated by at least half the period,
which is at least $1/2$ in these units.
The convention on local values permits this
calculation without a smooth extension.

## 2. Linear gains with varying tests

For the exponents used in inverse §1, keep
a fixed spare unit of input cover exponent
when necessary. Concretely take the iterated
norm with cover exponent two and produce
exponent $A\ge4$ before using that spare
unit on restrictions and moment factors.
The proof of [linear (1)](overlap_division_linear_dec24.md)
with input exponent one gives all these
output bounds. With tests depending on
the root and the term, its first line
still holds from the input to the coarser
test norm. To see this, the absolute row
bounds, Taylor estimates, flag attachments
and Gaussian integrations use the common
entry bounds. The one-slot zero at flat
links and the gradient identity hold for
every tested input, since the profiles
take no part in the gauge transformation.
Even the unsuppressed flat product is
estimated by the absolute row sum there.
Thus there is an entrywise common majorant
before summing output slots. Testing at
$s$ restricts the input set at $s+1$.

Use one or two profile arguments. Define
$P_w^{\rm c}G$ by the reading $P_w$ on
the short regular terms with the profiles
constant one in their common lifted frames.
Long and exceptional terms have no reading.
Use $w$ according to the total field
parity as before. Then with one prescribed
input root and with $P_w^{\rm c}G=0$,
$$
       \boxed{\displaystyle
       \|T_sG\|_{A,s}+|u_s(G)|_s
                 \le C_A L^{-w-\nu}\|G\|_{2,s+1}.}                 \tag{3}
$$
The second norm subscript means the test
scale. The scalar uses the output support
exponent in the left side. On short
terms replace all arguments by their
values at the input root, one at a time.
Every difference uses (2) on its own
support, absorbing $1+n$ in the spare
input exponent. The remaining numerical
array is multiplied by the same one or
two values on every short term. It has zero
reading and the second line of linear (1)
applies to its sum. When the common short
aggregate is moved to the output ball,
the old test arguments are still below
that support. Long and exceptional inputs
have the stronger estimates of linear §2.
This proves (3), also when a flag in the
common ball requires restoring a term
which vanished in the sum. Such a restoration
is estimated before using any cancellation.

## 3. The actual diagonal lift

For one profile $f$ set $D_N^o(f)=U_N^o f(a_N o)$.
For two profiles $f_1,f_2$ of the same
parity use $D_N^o(f_1,f_2)=U_N^o
f_1(a_N o) f_2(a_N o)$ in the even space
$w=3$. All maps act on the orientation
coefficient on the right. At the next
levels use the **same numerical matrices**
as in inverse (1):
$$
        D_s^o=L^{-4}
          \sum_{\substack{u\ {\rm at}\ o\\\mathrm{children}}}
                             T_s D_{s+1}^u M_s^{-1}.                \tag{4}
$$
The preceding arguments of $D$ are held
throughout this recursion. The column
records the nonscalar output. Each linear
scalar is extracted separately. In the
two-profile case the input operator and
both profile arguments are at **one and
the same original site**. Distinct tag
variables remain in their prescribed order.

Every argument of every entry of (4)
is in the microscopic cell below $o$,
even if the entry reads more gauge links.
On constant tests in that cell (4) is
exactly $U_s^o$, by induction starting
at $N$. In particular
$$
 \boxed{\displaystyle
         P_w^{\rm c}D_s^o=1,\qquad
                     \|D_s^o\|_{A,s}\le K_A .}                    \tag{5}
$$
Here the first identity uses constant tests
on each of the short terms. For the norm,
expand the tested profiles about their
values at the output site. The constant
term is uniformly bounded by inverse (2).
A difference on any one child cell costs
at most $C L^{-\nu}$ at the child test
scale. Its supremum is bounded by
$C a_s/\rho_s$ for displacement across
the parent cell and its Lipschitz part
by $L^{-\nu}$. For the supremum here
we use $n_0\ge L$, allowed by the
finite-mesh delay $2\pi/n_0\le e^{-L}$.
For a difference of two products use a
telescoping sum with two terms. In applying
the linear map to a child's column, the
only values of this difference that need
be tested are in that child's cell. One
may equivalently use the cell norm alone
for columns in this induction. On passing
to the norm in §1 one restricts the tests
to that cell. By the first bound in §2
and inverse (2) the difference terms cost
at most
$$
          C_A L^{-\nu+1/100}
                        \sup_u\|D_{s+1}^u\|_{A,s+1}
$$
in that cell norm. Take $L$ so the multiplier
is below $1/2$. This proves (5), including
the scalar-free action at the first step.
The same proof uses the finite raw cost
at $N$.

In particular a linear physical smearing
at this resolution is $a_s^4 D_s^o C_{s,0}v_0$
at root $o$. At $s=N$ this gives exactly
the bare expression in inverse §3. On adding
a prescribed diagonal term $D_t^o v$ at
level $t$, the preimage in any one child
at level $s>t$ is given by (4) with
reading coordinate
$$
             L^{-4(s-t)} C_{s,t} v,\qquad
             \|L^{-4(s-t)} C_{s,t}\|
                        \le L^{-(4-w-1/100)(s-t)} .                 \tag{6}
$$
Here a child at level $s$ means a descendant
at that level. The signs on the two odd tests
in the even lift cancel. Setting the bare
coordinate by (6) simultaneously on all
descendants gives exactly the prescribed
term on return, with all intervening
linear scalar changes still recorded.
This implements local counterterms without
a nonlocal choice of the profile argument.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
