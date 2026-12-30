# Physical source lists and a decreasing sequence of spectral thresholds

Use the exact parameters, operator and coefficient signs of [README](README.md).
Keep $\rho^2=\ell/L$, $\ell=1+\log\beta$, $L=\lfloor\beta^{1/12}\rfloor$,
$w=a\beta^{-1/40}$ and $s_0=\ell^{33}\beta^{-3/2}$.
Write $G$ for the good event of [projection](projection.md),
$H_r=\prod_{j>r}\sigma_j$ for the complementary product and
$l=\#\{j:\sigma_j\le w\}$. All source estimates below use **one**
Majorana. The source norm is F (20), with the sum of all tag radii
at most $R$. Write $\mathcal N$ for its integral divided by $z_h$.
A bounded spectator of modulus at most one is harmless. Subscripts
$2r$ on the ordinary polynomial count ordinary Grassmann source slots
before multiplying by the mixed exponential.

## 1. A volume bound specific to the physical rows

On $G$, for any $k\le 2l$ projected rows of the physical dictionary,
write $Y$ for their $k$ by $2l$ matrix in the low skew coordinates,
without the $\sqrt a$ factors. Then
$$
 \sqrt{\det(YY^\dagger)}\le (C_d\rho)^k (k!)^{-1/4}.              \tag{5}
$$
To see this, the global energy test of [projection §2](projection.md)
and the deterministic inequality A/low count (1) give
$2l\le C V(w^4+N^{-4}+\beta^{-1})\le C_d a^{-4}/\beta$.
Indeed the sum of squared local adjoint maximum chords is at most a
constant times the sum of corrected fundamental deficits. The heat
estimate in that inequality uses only unitarity of winding transports,
and its form estimate uses flat spin signs on faces. Thus it works
for every $B$ and four AP cuts.

For $1\le j\le k$ the $j$-th singular value of $Y$, in decreasing
order, is at most $C_d\rho\sqrt k\, j^{-3/4}$. For bounded $j$ this
follows by the Hilbert–Schmidt norm and (2). For larger $j$ partition
a fixed physical box containing the support into cubes of mesh
$\asymp j^{-1/4}$, using a sufficiently small fixed multiple of
$j^{1/4}$ intervals per axis. Assign each **whole subbox** of (2)
to the mesh cube of its center. Approximate each profile by its value
at one fixed point of that cube, taken in the same physical lift
with zero extension. The subbox diameter is $O(ab)$, and
$$
 ab\le C_d\rho j^{-1/4}
$$
because $j\le C_d a^{-4}/\beta$. Only a fixed margin extension is
needed, choosing the bounded-$j$ case large enough. Use the same
partition for every profile. The approximating rows, projected on
the same spectral subspace, span dimension at most $j/2$ since a
cube gives at most $12\cdot4$ column-spin choices. The residual
has supremum norm $O_d(j^{-1/4})$ and oscillation $O(ab)$ within
each subbox. Formula (2) bounds its projected row norm by
$C_d\rho j^{-1/4}$. Here $\Pi_w\le\Pi_t$ and the row norm in the
skew frame is the projected norm of the conjugate column since
$D^\dagger D=\bar Q\,{\rm diag}(\sigma^2)\,Q^T$.

The squared Hilbert–Schmidt error is at most $C_d k\rho^2 j^{-1/2}$.
It dominates $(j/2)$ times the squared $j$-th singular value by
intersecting the span of the top $j$ right singular vectors with
the kernel of the approximation, a space of dimension at least $j/2$. Multiply the singular bounds and use
$k^{k/2}\le e^{k/2}\sqrt{k!}$ to prove (5). In particular the
gain concerns **actual physical rows** even if the profiles are
selected after seeing the field within their prescribed unit class.
It does not hold for an arbitrary norm ball of fine rows.

## 2. Bound on every ordinary list and improved high error

We give the paired determinant step to make the dependence on
[P/degree (1a)](README.md) explicit. For $2r$ rows of any complex
matrix with columns in pairs, the sum of the absolute determinants
on all $r$-pair subsets is bounded by the exterior volume. Rank
loss gives zero. Otherwise whiten the rows by the inverse square
root of their Gram matrix, extracting the volume. For the resulting
coisometry fix one pair. Determinants containing it vanish for a
dependent pair. Otherwise project all remaining columns to its
orthogonal complement. They form a coisometry onto that space,
and each determinant factors in modulus into the pair area and a
projected determinant. Induction from zero rows bounds the sum for
this pair by its area. Summing counts each determinant $r$ times
and the areas total at most half the squared Hilbert–Schmidt norm,
namely $r$, as required for $r>0$.

Apply this argument to the low coordinates. Each complementary
product costs at most $H_r$. The original signs in F (16) are
unchanged, and taking absolute values before grouping equal labels
can only increase the result. Summing over distinct tags costs
$R^{2r}/(2r)!$. Thus on $G$
$$
 \|\mathcal Z_{{\rm ord,low},2r}\|_{radii,\rm var}
 \le H_r\frac{(C_d R^2 a\rho^2)^r}{((2r)!)^{5/4}}
 \le H_r\frac{x^r}{(r!)^{5/2}},\qquad x=C_d R^2 a\rho^2.           \tag{6}
$$
Use $(2r)!\ge(r!)^2$. This includes $r=0$ and is zero on the left
for $r>l$. The mixed exponential costs $\exp(C_d R^2)$ on $G$ by
its degree-two entries. All constants in $x$ are independent of $r$.

The high factor still splits off as in F (20) without inverting
any zero slot. Weight its ordinary skew coordinates by
$\sqrt{a/\sigma}$ on each $\sigma>w$. The squared row norm is bounded by
$$
 B^2\le C_d(a\rho^2/w+a/t)\le C_d\ell\beta^{-7/120}.
$$
The paired determinant bound and tag sum give
$\cosh(R B)-1=O_{d,R}(\ell\beta^{-7/120})$ for the nonempty factor.
The hyperbolic cosine here involves **only** the invertible high
columns of the massless factor. It uses no sea-mass comparison.

On $G^c$ the full physical row bound $C\sqrt\beta$ gives mixed
cost $e^{C_R\beta}$. The original complementary products satisfy
$H_r\le C(u)u^{-r}$ with $u=\beta^{-1}$. The same paired bound
with the full row norms gives total ordinary variation at most
$C(u)\cosh(C_R\sqrt a\,\beta)$. Formula (1) absorbs these costs.
Submultiplicativity in marked lists and tags therefore gives
$$
 \mathcal N(\mathcal Z_0-\mathcal Z_{\rm low})
 \le C_{d,R}\ell\beta^{-7/120}\mathcal N(\mathcal Z_{\rm low})
      +e^{-c_d V\rho^2}.                                           \tag{7}
$$
This sharpens the power $1/120$ in F (20) and retains the same
physical window. Replacing $w$ throughout by $a\beta^{-\gamma}$
for fixed $0<\gamma<1/12$ gives power $1/12-\gamma$ in (7),
with the same proof. The error remains relative.

## 3. A scalar sufficiency condition and the range controlled now

For $x>0$ put
$$
 T_j=x j^{-5/2},\qquad
 \mathcal C(x)=\prod_{j=1}^{6V}\max(\sigma_j,T_j)
    =\max_{0\le r\le6V} H_r\,x^r/(r!)^{5/2}.                       \tag{8}
$$
The favored threshold slots are an initial segment by the opposite
orders. This proves the equality, including zeros and ties.
For $x=Aa\rho^2$ with fixed $A$ the maximum can be restricted to
$r\le l$ eventually since $T_1<w$. Define
$I(x)=z_h^{-1}\int\mathcal C(x)d\mu_B$ with the actual gauge weight.
Using $\sum_{r\ge0}2^{-r}=2$ in (6), we obtain
$$
 \mathcal N(\mathcal Z_{\rm low})\le 2e^{C_d R^2}I(2x)+e^{-c_d V\rho^2}.
                                                                    \tag{9}
$$
Thus uniform boundedness of $I(Aa\rho^2)$ for all fixed $A>0$
suffices. There is no claim of necessity for these physical tags.
For a single specified $R$ one sufficiently large fixed $A$ suffices.

Here is an unconditional tail statement. For large $N$ take
$J=\lceil C_*V s_0/\log N\rceil$ with sufficiently large constant
$C_*$, independent of $N$. For every fixed $A$ and $x=Aa\rho^2$,
$$
 \frac1{z_h}\int\sum_{r\ge J}^{6V} H_r x^r/(r!)^{5/2}\,d\mu_B
          \le e^{-c V s_0}.                                        \tag{10}
$$
Indeed by (4) this is at most
$e^{CVs_0}\sum_{r\ge J} (e^{5/2}x\beta/r^{5/2})^r$.
Since $\log J=(4+o(1))\log N$, the log of the base is at most
$-(11-o(1))\log N$ uniformly there. Choose $C_*$ after the
constant in (4). The same tail estimate holds for the physical
low ordinary terms after multiplication by the mixed factor, by
(6) on $G$ and the preceding exceptional estimate elsewhere.
It bounds the part with at least $J$ **ordinary low pairs**.
The elementary spectral count alone allowed order $V/\beta$,
and even $V(\log\beta/\beta)^2$ from F/independent volume is
asymptotically larger than $J$. The absolute tail argument applies
under $\mu_B/z_h$ even on components invisible to $c_h\,d\mu_B$.
It leaves an increasing range $r<J$ open.

More precisely the all-$A$ criterion (9) is equivalent to
$$
 \lim_{r\to\infty}\left[
 \sup_{N:\,r<J,\ r\le6V}
 \frac{(a\rho^2)^r\int H_r\,d\mu_B}{(r!)^{5/2}z_h}
 \right]^{1/r}=0                                                  \tag{11}
$$
**and** finiteness of the corresponding supremum for every fixed $r$,
including $r=0$. Use zero for empty suprema and take $N$ along the
fixed-side sequence beyond the common positivity onset. One direction
uses (8) at every $A$, the other sums the majorants and applies (10).
This criterion is for the scalar integral alone.

## 4. What the previous enlarged test would imply

In P/envelope (5) with budget $b_0=B_0\sqrt a\,\beta^{-1/60}$ for
one fixed $B_0>0$, the previous scalar is
$E(b_0)=\max_{r\le l}H_r(b_0/(2r))^{2r}$, with zeroth term $H_0$.
The ratio of the multipliers in (6) to those of $E$ for $r\ge1$
is bounded by
$$
 \left(C_{d,R,B_0}\ell\beta^{-1/20}r^{-1/2}\right)^r .
$$
This follows from $r!\ge(r/e)^r$. Thus a uniform bound on that
**one** integral over the old good event would imply vanishing
$O_{d,R,B_0}(\ell\beta^{-1/20})$ of the integrated physical nonempty
ordinary low lists for **every** fixed $R$, including the mixed factor.
By (7) this extends to all nonempty ordinary lists, where nonempty
means at least one ordinary pair before multiplication by the mixed
factor. For $h=1$ the mixed-only constant term is zero, whereas for
$h=0$ it is bounded in $\mathcal N$ by the row estimate and (1).
These implications use $G$ contained in the old good event.

For $h=1$ the two-ordinary-row low term already obeys the unconditional
bound $O_{d,R}(a\rho^2)+O(e^{-c_d V\rho^2})$ by (6) and $H_1=c_1$.
It includes marks at zero. More generally no degree $2r$ sees fields
with $s>r$. This is not a restriction to $s=h$. At $r=h+2$
P/degree proves detection by unrestricted fine words. The separate
[physical detection proof](detection.md) establishes existence of
physical tags detecting that stratum. No estimate here divides by $c_h$ on those strata.
