# From a compact transfer estimate to rapid decay

We follow [the January 1 enclosing-test argument](../overlap_adjoint_20261205/overlap_ward_rapid_jan01.md), in the selected sector and before removal of numerical contacts. Fix a representation $U$ with spectrum in the forward cone, `Recon.IsHeat` and a finite nonempty family of `Recon.PointForm` operators $F_i$. The continuous-time application uses the entire continued tensor and its adjoint. Indices may include fixed phase conventions. The second family indexes the first derivatives.

## 1. The original operators

Write $P_E$ for the orthogonal projection onto `U.low E`. [PhysicalCuts](TargetStressDecay/PhysicalCuts.lean) proves closedness directly from the defining symbol tests. Smearing preserves the space and its orthogonal complement. The [projections](TargetStressDecay/Invariant.lean) commute with all those multipliers and converge strongly to the identity. [Tail](TargetStressDecay/Tail.lean) uses a smooth cutoff equal to one up to $E'<E$ and supported below $E$. Taking $E'$ up to $E$ gives the complement estimate $\exp(-sE)$ for the time $s$ heat operator $H_s$ in either order. Atoms at $E$ require no exception.

For $s,E>0$ multiply $\exp(sp_0)$ by a smooth compact cutoff equal to one near the portion of the cone below $E$ and project to $P_E$. The resulting $J_{s,E}$ inverts $H_s$ on that band in both orders. [Sharp](TargetStressDecay/Sharp.lean) gives $\|J_{s,E}\|\le\exp(sE)$ by uniqueness and arbitrarily small enlargements of the cutoff. Set

$$ T_i(E)=J_{1,E}F_i(1)J_{1,E}. $$

The heat identity implies $T_i(E)=J_{s,E}F_i(s)J_{s,E}$ for every $s>0$ and $P_x T_i(y) P_x=T_i(x)$ whenever $0<x\le y$. See [Slice](TargetStressDecay/Slice.lean). Consequently

$$ B(E)=\max_i\|T_i(E)\|\le e^2D(1/E),\qquad D(r)=\max_i\|F_i(r)\|. $$

Use monotonicity for $E\le1$ and the point-form growth bound above 1 to obtain $B(E)\le W(1+E)^m$, with $W\ge0$ and integer $m\ge5$. No extra power bound on an unheated point operator is needed.

[Identity](TargetStressDecay/Identity.lean) proves
$$
\|F_i(r)-P_EF_i(r)P_E\|\le 2 e^{-rE/2}\|F_i(r/2)\|,
\qquad P_EF_i(r)P_E=H_r T_i(E)H_r .
$$
The cut operators determine the **given** heat family in norm. Telescope the two endpoints on the dyadic cuts $2^j/r$. Each difference has a factor above the preceding cut and gains $\exp(-2^j)$. Polynomial growth times this exponential is summable. [Heat](TargetStressDecay/Heat.lean), [Limit](TargetStressDecay/Limit.lean), [Cofinal](TargetStressDecay/Cofinal.lean) and [Rates](TargetStressDecay/Rates.lean) pass any power $E^k$ to $r^{-k}$. For little-o, apply the error bound at $E=L/r$. The big-O bound at $r/2$ controls the scaled error by a constant times $\exp(-L/2)$ uniformly for large $r$. Fix $L$, use little-o on the cut, then increase $L$. The converse follows from the first display for $B$.

## 2. The two estimates at one scale

Let $G(E)$ be the maximum of the derivative norms, $b(E)=B(E)/E^5$, $g(E)=G(E)/E^6$. Work up to $e>0$. At $0<t\le E\le e$ the resolution of each $T_i(E)$ starts at operator norm at most $a E^{7/2} t^{3/2}$. Its increments have norm at most $b_0 G(E)/(2^j t)$, with the limit taken on matrix elements. Summing and inserting $t=E/y^2$ gives

$$ b(E)\le A(y^{-3}+y^2g(E)),\qquad y\ge1,\qquad A=\max(a,2b_0). $$

This argument covers a vanishing derivative without dividing by its norm. A single increment with all later increments zero is also sufficient.

Set $R=L/E$, $L\ge4$. For each derivative the [local action hypothesis](TargetStressDecay/Point.lean) gives the large test $K$ and regularizations $D_n$ as coherent compressions. At $E$ the test costs $u R^4B(E)$ and each regularization at $F$ costs $B(F)$. Between $P_{E/2}$ and $1-P_{2^j E}$ the test at $F=2^{j+1}E$ costs at most $v R^4 (L2^j)^{-N} B(F)$ in **each** orientation. At fixed $n$ insert the successive middle cuts into the commutator. Pairwise subtraction leaves exactly the shell in each order, by coherence. Pass to the weak limit first in the intermediate cutoff and then in $n$, allowing the phase of modulus one. [Outer](TargetStressDecay/Outer.lean) and [Point](TargetStressDecay/Point.lean) prove

$$
G(E/2)\le 2u R^4 B(E)^2+
2v C^2 R^4 E^{10} L^{-N}\sum_{j\ge0}2^{2m(j+1)-Nj},
$$
provided $B(2^j E)\le C E^5 2^{mj}$ for all $j\ge0$. The latter follows uniformly for $E\le1$ from smallness at zero, monotonicity and polynomial growth. The finite test below gives a different way to supply it.

Since $N>2m$ is an integer, the sum is at most $2^{2m+1}$. For $N>24$ this gives

$$
g(E/2)\le K\{L^4 b(E)^2+L^{-21}\},\qquad
K=64\max(2u,2v C^2\, 2^{2m+1}).
$$

## 3. One order for every power

Assume $x\ge2$ and $b(E)\le x^{-125}$. Use $L=x^{10}$, so both terms in braces are bounded by $x^{-210}$. Apply the low estimate at $E/2$ with $y=x^{42}$. We get

$$
g(E/2)\le 2K x^{-210},\qquad b(E/2)\le A(1+2K)x^{-126}.
$$

For any desired geometric ratio $r\ge1$, take $x_0\ge\max(2,A(1+2K)r^{125})$ and $x_j=x_0 r^j$. Choose $E_0$ with $b(E_0)\le x_0^{-125}$. The bound propagates to $E_0/2^j$ with $x_j$. Monotonicity of $B$ interpolates to every lower energy. Increase the constant for higher energies using the fixed growth bound. This proves (2) with a **single** transfer order. See [Gain](TargetStressDecay/Gain.lean), [Dyadic](TargetStressDecay/Dyadic.lean) and [Rapid](TargetStressDecay/Rapid.lean).

At $N=24$, $B=E^8$ and $G=E^{11}$ satisfy the original two scalar inequalities on $(0,1]$ with unit coefficients and $m=11$. For the first inequality split at $t=E^3$, for the second at $L^4 E=1$. Also $b(E)\to0$, but $B$ fails a ninth-order estimate. This shows sharpness for the inequalities used by the iteration alone.

## 4. A finite calibration instead of a limit assumption

Keep the representation and both estimates in §2. Fix $m,W,a,b_0,u,v,e,N$ before checking the data. Write $R_0(x)=\exp(2)D(1/x)$. Ask for $C\ge\max(1,2^m W)$, $0<E\le\min(1,e)$, and an integer $J\ge0$ with $2^{J+1}E\ge1$, satisfying

$$
R_0(2^j E)\le C E^5 2^{mj}\quad (0\le j\le J),\qquad
\frac{R_0(E)}{E^5}\le [\max(2,4A(1+2K))]^{-125}.
$$

Here $K$ uses that same $C$. Above the finite list, growth supplies all bounds. At each new lower window pass on the bounds already available at higher windows using $m\ge5$. Obtain the new bottom bound by the calculation of §3 with $x_j=\max(2,4A(1+2K))(101/100)^j$. The inequalities $2\le(101/100)^{125}\le4$ prove both propagation and $b(E/2^j)\le 2^{-j}$. Interpolation gives $B(x)\le 64x^6/E$ for $0<x\le E$. This implies the initial little-o assumption for §3.

Conversely, little-o for $B/E^5$ gives little-o for $r^5D(r)$ by §1. Choose $C$ large enough for the uniform fifth-order heat bound and for growth. Then fix a sufficiently small $E$ for the second inequality, before choosing $J$. This proves the equivalence in [Soft](TargetStressDecay/Soft.lean) and [Final](TargetStressDecay/Final.lean).

The argument is sectorwise. It proves neither availability of that finite test on an interacting sequence nor a uniform choice across sectors.
