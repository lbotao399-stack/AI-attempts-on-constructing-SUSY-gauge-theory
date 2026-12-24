# Uniform differentiation in the fluctuation scale

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C15. Li Botao, operator. OpenAI Codex GPT-6 /root,
24 December 2026 UTC. Use [scales (1)–(6)](overlap_full_activities_scales_dec24.md)
through **e70ca7980ca386acf0c1447a9bde341672d3717c**.
We need unscaled gauge derivatives for the physical operator
tests. Dividing the fourth marked estimate by the fourth
power of its radius would allow a cost of order $\beta^2$.

## 1. The partially integrated density

Use $t=\beta^{-1/2}$, with $t$ also taking negative values
for the proof, at fixed mass and period. Set the freely
specified outgoing links to $V_e=\exp(t X_e)$ in the real
sphere coordinates with $|X_e|\le1$. Denote the full
density after the indicated blocks by $\rho_b(V)$ for
$b=3,9$, with original tags still present. In the absence
of other sources this density includes the entire outgoing
field $\chi_b$. Write $V_b=(N/b)^4$ and
$n_b=3(N^4-V_b)$ for the number of hard three-vectors.
It is the number of fine links minus the tree links and
the solved links. Define
$$
 \begin{aligned}
 B_b(t)&=6N^4(t^{-2}+\log w(1))
           +n_b\bigl[\tfrac32\log(2\pi t^2)+\log J(0)\bigr]
           +6V_b\log c_b,\qquad c_b=(1-1/b)/2,\\
 {\cal L}_b(t,X)&=\log\rho_b(\exp(tX))-B_b(t).
 \end{aligned}                                                       \tag{1}
$$
The subtracted constants use [the exact direct kernel](uv20_exact_blocking.md)
and the chart of [reserve (1)](overlap_full_activities_reserve_dec24.md).
For two successive kernels the difference of the kernel-only
constants is independent of $t$ and bounded per final site.
It is retained in $\mathcal L_b$. For nonzero $t$ sufficiently
small the ordinary gas logarithm exists by scales §3.
Each estimate below is uniform at fixed $b$ and for $0\le m\le1$.

For every fixed nonnegative integer $j_0$ the function
$\mathcal L_b$ extends to $t=0$ with bounded derivatives
in $t,X$ through total order $j_0$. More precisely, one
may use (1) of [domain](overlap_full_activities_domain_dec24.md)
for the local terms, with the derivative sum now on the
$X$ variables, and also sum the $t$ derivatives through
the remaining order. The support exponent and per-slot
radii are positive and independent of $N,t$. The scalar
constant uses its per-site bound. Choose all smooth bounds
above through a sufficiently large fixed order, for instance
$k=4j_0+16$ in scales, and reduce the exponent and the
radii in the present estimate if needed.

## 2. Removing apparent poles before taking derivatives

First consider the last integration. The scaled coarse chord
and imaginary part use the smooth identity
$$
   \frac{U(t)-1}{t}=\int_0^1 U'(rt)\,dr,\qquad U(0)=1.              \tag{2}
$$
In a product face the condition at zero is imposed on the
face. Thus (2) is valid also in a fixed gauge transform of
the link family. Each hard logarithm is $t(y+T_J\phi)$.
Consequently every scaled fine face difference has bounded
derivatives with a polynomial majorant in one plus the
maximum of the absolute Gaussian variables on its finite
support. This follows by (2), the product rule and the
real exponential derivative integrals in weights §2.
The degree can depend on the derivative order. The estimate
holds on both sides of zero. The inputs to the cutoff
functions are squared scaled chords divided by fixed squared
thresholds. The factors with a negative second power of
$t$ in the exponent have two scaled differences or two
scaled hard coordinates already inside their quadratic
expressions. This includes the inherited positive matrices.
No derivative is estimated by differentiating $t^{-2}$
in isolation.

For $b=9$ an evaluated incoming label is itself a local
integral. Keep its finite choices and open the Gaussian
integral for that label in this differentiation. The
incoming links seen there are the hard exponentials times
the reference links in the last step, with the actual
independent frame rotations. At zero these links are a
pure gauge, since the unrotated hard exponentials and
the unrotated reference links are identity. Faces equal
identity, which is exactly the hypothesis of (2). At
this earlier level the same differentiation gives
polynomials in one plus the maxima at **both** integrations.
Each division by $t$ in (2) uses one extra derivative of
the inner link word. A second use in the earlier level
therefore needs at most two extra orders along a path.
The only other lost order is the interpolation derivative
of weights (6). The number of uses of (2) in a product
does not add orders along a single path. The stated $k$
suffices. A large derivative of an inherited face cutoff
at a transition is covered by this computation, with
$R_{\rm in}$ and $R$ fixed. There are no derivatives of the
Gaussian threshold indicators. All logarithm chart factors
and their derivatives are genuine smooth compact factors
in (1) of reserve.

For negative $t$ use the same changes of variable with
$t$ in place of $1/\sqrt\beta$ in the unscaled logarithms,
$t^{-1}$ in the scaled faces, and $|t|$ in the Lebesgue
Jacobian. All preceding modulus estimates are unchanged.
The density is exactly the same function of $t^2$ at
fixed $V$. In particular
$$
                  {\cal L}_b(-t,X)={\cal L}_b(t,-X).                \tag{3}
$$

## 3. Uniform summation of these derivatives

Here one needs a bound on the differentiated *series*, as
opposed to smoothness on each finite torus. We spell out
the slack in using [integral §§2–4](overlap_full_activities_integral_dec24.md).
At a fixed $J$ keep the undifferentiated short majorants
**with** the positive upper cutoff $t_0$ from (4) of scales,
in place of $1/\sqrt\beta$. These give exactly the same
primitive tests for $0<|t|\le t_0$. Use positive majorants
for the short deviations even if they vanish at $t=0$.

For a derivative hitting an optional gauge or Haar factor,
replace its small bound by the differentiated bound above.
There are a bounded number per site and a bounded diameter
for these factors. Equivalently include a positive floor
smaller than $P^{-120}$ divided by the local incidence
bound times the support weight, for each of these labels,
in the short budget. This still fits both strict root tests
of scales. Any such replacement then costs a constant
depending on $J,t_0,k$ times the indicated polynomial.
For scalar and matrix terms keep the **summed** derivative
bounds of the original expansions. They dominate all
evaluated derivatives by the same chain rule (5) of
[weights](overlap_full_activities_weights_dec24.md) with
a polynomial in the Gaussian variables in place of (4)
there. A differentiated short difference can lose its
factor $t_0$ at cost at most a fixed multiple of $1/t_0$
upon using these original derivative bounds times $t_0$
as its majorant. Do not assign a floor per network word.
For long terms the same summable tail with a polynomial
prefactor applies. The exponential retains its zero-order
value. For every differentiated product the number of
replacements is at most $j_0$.

Here is the corresponding argument for an evaluated
incoming gas label. Use its component sum before applying
the rooted bound. At derivative order zero the bounds of
integral §2 apply with the **same** earlier factors
on every allowed tuple. At positive order, (2) and the
preceding paragraph cost at most a constant times a
polynomial in the size of that component before joining
and the maximum Gaussian variables. The sum in derivative
locations on outgoing links is included by counting the
finite local supports in (2), and the existing ordered
derivative sums on the nonlocal terms. In the earlier
integral absorb the polynomial in its large variables by
the reserved $\zeta/4$ of integral §2. The later Gaussian
maximum remains outside this bound. A fixed polynomial in
the earlier total support size is absorbed by the decoration
$e^{u n}$ of integral §4 with a fixed larger constant,
since $\sup_{n\ge1} n^l e^{-un}<\infty$ for every fixed $l$.
Thus the **sum over earlier label choices** with their
support and omission prices has a finite rooted bound for
each such derivative, times a polynomial in the later
Gaussian maximum. One may keep a distinct majorant for each
earlier label by assigning the same decorated weights as
in integral (6) and enlarging the constant at the marked
positions. No factor per unmarked occurrence has increased
apart from the fixed short budgets already allowed.

In the later integral at most $j_0$ such marked positions
occur. Apply the later $\zeta/4$ and $e^{u n}$ in exactly
the same way. In the ordinary disjoint logarithm the
remaining polynomial in the total number of sites with
multiplicity is summable by giving up half the last
logarithm support reserve. In detail, in the proof of
domain §3 one may carry $e^{u|X|/4}$ on every joined
label at the logarithm stage, using exponent $s_{\rm out}/2$
on the union and keeping $u$ for the children, since
$s_{\rm out}/2\ge u/4$. This pays the polynomial even
when supports coincide repeatedly. These estimates prove
termwise differentiability by dominated convergence up to
zero, using the smooth expressions (2) also **at** zero.
The regular terms in the logarithm left after (1) have the
same bounds by their finite forms and weights (1)–(2).
In particular there is no factor $N^4$ in the bound on
a derivative with a fixed external site.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
