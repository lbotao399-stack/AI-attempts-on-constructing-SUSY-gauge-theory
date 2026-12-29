# Probability of light vectors in the classical SQCD limits

Even when the scalar almost surely breaks all continuous color, arbitrarily small vector masses occur. We compute a sharp power for **each ordered mass**, the multiplicity and coefficient at the bottom, and the finite-size transition. The questions here concern the weak trajectories of [Limits](sqcd_limits.md) and [Large boxes](sqcd_volume.md). All finite-$N$ statements below come **after** the small-coupling limit at that $N$. In particular none of the small-probability equivalents is deduced from an unquantified error in a finite-$g$ expectation.

Use the four families, constants, metric, ordered Gram eigenvalues and $b$ of [Squark spectra](sqcd_spectra.md). First assume $n>3d$. Write
$$
   U=N^2\rho^2,\qquad \rho=N^{-2/3}(\log N)^{-1/6},\qquad
   Z=z_0/\rho,\qquad
   0<\lambda_1\le\cdots\le\lambda_d
                        \quad\text{for the spectrum of } M(Z).
$$
$U$ is a scale, with no gauge argument. Use $\nu_N,\nu_\infty$ of Large boxes. In spacetime units with $a=\ell\rho$ the squared masses are $\lambda_i/\ell^2$. The unit-section result for $n=3d$ is in section 6.

## 1. Small blocks

Take any $1\le k\le d$. Define $B_0=0$ and
$$
          j=\min\{i:B_i\ge k\},\qquad C_i=A_i-2B_i,                 \tag{1}
$$
using Squark spectra (8). The $B_i$ count all eigenvalues with multiplicity. The $A_i$ and the $C_i$ are positive for $1\le i\le c$. We have
$$
         b_1 s_j\le\lambda_k(s)\le b_2 s_j                        \tag{2}
$$
with strictly positive group-dependent constants. In fact $M=\sum s_i H_i$ in one frame with fixed $H_i\ge0$. At $(0_i,w)$, meaning $i$ zeros followed by $c-i$ strictly positive entries, the kernel is the Lie block on just the $i$ zeros, of dimension $B_i$. This follows from the pair spectrum and the compressed diagonal in Squark spectra section 3. Compare below with $s_j M(0_{j-1},1,\ldots,1)$ and above by testing on the $B_j$-dimensional block, and apply min-max.

Let $\lambda^{[i]}_l(v)$ be the $l$-th ordered mass square of the group with size $i$ in the **same family**, evaluated at $v$. We use this matrix for $B_i>0$ without any matter dimension change in the density. At fixed $0<v_1<\cdots<v_i$ and fixed ordered positive $w$,
$$
        t^{-1}\lambda_l(tv,w)\longrightarrow \lambda_l^{[i]}(v)
                       \qquad (l\le B_i).                         \tag{3}
$$
Above $B_i$ the limits without division by $t$ are the positive spectrum at $(0_i,w)$. To see (3), split off the kernel at $t=0$. The complement block stays bounded below, its coupling is $O(t)$, and its Schur correction at spectral parameter $O(t)$ is $O(t^2)$. The compression of the first derivative to the kernel is exactly the size-$i$ mass form. This argument allows repeated and crossing eigenvalues. For $i=c$ use homogeneity.

Write $L_i(v,h)$ for (1) of Squark spectra in $i$ variables, keeping $a,\beta,f-c,\delta$ of the **original** family and $|h|<v_1$ for $\delta=1$. Throughout, omit $h$ and $dh$ for $\delta=0$. For the complement put
$$
   L_{>i}(w)=\Delta(w)^\beta\prod_p w_p^{a+\beta i},\qquad
   \Pi_i(v)=\prod_{l=1}^{B_i}\lambda_l^{[i]}(v),\qquad
   \Pi_{>i}(w)=\prod_{l>B_i}\lambda_l(0_i,w).
$$
Under $(s,b)=(tv,w,th)$ the measure $t^{-A_i}L\,d^cs\,db^\delta$ tends pointwise to
$L_i(v,h)L_{>i}(w)\,d^iv\,dh^\delta\,d^{c-i}w$ and is bounded above by it. This follows by bounding cross differences by the larger entry and $w_p^2-t^2h^2$ by $w_p^2$. Empty products and zero-dimensional integrals equal one.

## 2. Large-volume law

Use $\mathcal K$ of Squark spectra (2), $T=\operatorname{tr} M^3/(16\pi^2)$, and $\mathcal J_\infty$ of Large boxes (1). Define
$$
 \begin{aligned}
   I_{jk}[f_0]
     &=\int_{\lambda_k^{[j]}(v)\le1}
             L_j(v,h)\, f_0(v)\,d^jv\,dh^\delta,\\
   P_j &=\int L_{>j}(w)\,e^{-T(0_j,w)}\,d^{c-j}w,\\
   K_0&=\mathcal K/\mathcal J_\infty .
 \end{aligned}
$$
All such integrals use ordered positive entries and the stated range of $h$. Then
$$
       \boxed{\displaystyle
       \nu_\infty\{\lambda_k\le t\}
            \sim K_0\,t^{A_j}\,I_{jk}[1]\,P_j
                         \quad(t\downarrow0).}                    \tag{4}
$$
Indeed scale only the first $j$ entries and the shift. By (2) the domain has bounded $v_j$, and $e^{-T}$ has a common integrable tail against $L_{>j}$ since $T\ge b\,s_c^3$. Equation (3) gives the limiting cut, whose boundary has zero volume by positive homogeneity. Dominated convergence proves (4) with a strictly positive finite coefficient. The same proof with bounded continuous observables gives the conditional limit of $(v,h,w)$ in this event. In particular the small and large blocks become independent. For $p>0$ the moment $\nu_\infty(\lambda_k^{-p})$ is finite precisely for $p<A_j$.

For $k=1$ the following table gives the exponent, the number $m_*$ of roots at this order, and their **common leading value** at the small block. Here $j_*$ denotes $j$ for $k=1$.

| Group | $j_*$ | $m_*=B_{j_*}$ | $\lambda^{[j_*]}$ | $\alpha=A_{j_*}$ |
|---|---:|---:|---|---:|
| $U(c)$ | 1 | 1 | $2v_1$ | $2(f-c)+1$ |
| $SU(c)$ | 2 | 3 | $v_1+v_2$ | $4(f-c)+5$ |
| $SO(c),O(c)$ | 2 | 1 | $(v_1+v_2)/2$ | $2(f-c)+3$ |
| $USp(2c)$ | 1 | 3 | $v_1$ | $2(f-2c)+1$ |

Consequently the expected counting measure $\sigma(E)=\nu_\infty(\operatorname{tr}\mathbf1_E(M))$ satisfies
$$
    \sigma([0,t])\sim C_* t^\alpha,\qquad
    C_*=m_* K_0 I_{j_*1}[1]P_{j_*}>0.                             \tag{5}
$$
All subsequent blocks have strictly larger $A_i$. In particular, a single small Gram eigenvalue in special unitary color of size at least two does **not** imply a light vector. The shift volume and the trace constraint both enter the power in this row.

## 3. A finite-size formula down to arbitrarily small thresholds

Put $H(t)=\vartheta_4(e^{-4\pi^2t})^4$ with the nome convention of Large boxes (10), and use its $\mathfrak c$ there. Set
$$
   D(x)=\int_0^\infty e^{-xt} H(t)\,\frac{dt}{t},\qquad
   g(x)=e^{2D(x)}\quad(x>0),\qquad g(+\infty)=1 .
$$
This use of $D$ is local to this note. As $x\downarrow0$, $g(x)\sim(\mathfrak c x)^{-2}$ by Large boxes (9)–(10). For every simultaneous limit $N\to\infty$, $t\downarrow0$ with $Ut\to\gamma\in(0,\infty]$,
$$
    \nu_N\{\lambda_k\le t\}
       \sim K_0\,t^{A_j}\,P_j\,
           I_{jk}\left[\prod_{l=1}^{B_j}g(\gamma\lambda_l^{[j]})\right].
                                                                    \tag{6}
$$
The coefficient is finite even at a finite positive $\gamma$, and recovers (4) at infinity. When $\gamma\downarrow0$ the small-block integral multiplied by $(\mathfrak c\gamma)^{2B_j}$ tends to $I_{jk}[\Pi_j^{-2}]$.

For $Ut\to0$ define
$$
 \begin{aligned}
    D_j &= I_{jk}[\Pi_j^{-2}]\,P_j,\\
    D_c' &= \int_{\lambda_k(s)\le1}
                  L(s,b)(\det M(s))^{-2}\,d^cs\, db^\delta
                                  && (j<c,\ C_c<C_j),\\
    D_{\log} &= I_{jk}[\Pi_j^{-2}]
        \int_{w_{c-j}=1}\frac{L_{>j}(w)}{\Pi_{>j}(w)^2}\,d^{c-j-1}w
                                  && (j<c,\ C_c=C_j).
 \end{aligned}
$$
The last integral fixes the top entry and integrates the smaller ones. The constants used in each case are finite and positive. With $h_0=\mathfrak c U$, we have the relative equivalent
$$
 \boxed{\displaystyle
 \begin{aligned}
   \nu_N\{\lambda_k\le t\}&\sim K_0\left(
             h_0^{-2B_j}t^{C_j}D_j+\mathcal E\right),\\
   \mathcal E&=
     \begin{cases}
        h_0^{-2d}t^{C_c}D_c',& j<c,\ C_c<C_j,\\
        h_0^{-2d}t^{C_c}\log(1/t)D_{\log},& j<c,\ C_c=C_j,\\
        0,&\text{otherwise}.
     \end{cases}
 \end{aligned}}                                                     \tag{7}
$$
Only the leading equivalent of the **sum** is meant. In particular one should not read a smaller summand as a controlled second-order term. The two terms can have comparable size. For $C_c<C_j$ the second crossover occurs at order
$$
                    t\asymp U^{-2(d-B_j)/(C_j-C_c)} .
$$
The exponent is strictly larger than one since $A_c>A_j$. For $C_c=C_j$ competition requires $\log(1/t)$ of order $U^{2(d-B_j)}$. A mere bound on the total variation error in the large-volume law would miss these regimes.

## 4. Proof of the crossover

For the proof take $a_N'=\mathfrak c_N U$ of Large boxes and remove the singular part of a single root exactly by writing
$$
 \begin{split}
      G_N(x)&=\frac{F_N(\rho^2 x)}{1+(a_N'x)^2},\\
   \prod_l\frac{F_N(\rho^2\lambda_l)}{(a_N'\lambda_l)^2}
      &=\prod_l G_N(\lambda_l)\,
            \sum_{S\subset\{1,\ldots,d\}}(a_N')^{-2|S|}
                              \prod_{l\in S}\lambda_l^{-2}.         \tag{8}
 \end{split}
$$
This density against $\mathcal K L\,ds\,db^\delta$ has normalizing integral tending to $\mathcal J_\infty$ by Large boxes. Its nonnegative terms allow separate estimates. Uniformly for $x\ge0$, $0<G_N(x)\le C e^{-b x^2}$, by (7)–(13) there. For varying $x$ the relevant sequential limits are
$$
 \begin{aligned}
   x\to x_0>0:\qquad &G_N(x)\longrightarrow e^{-x_0^3/(16\pi^2)},\\
   x\to0,\quad Ux\to u\in(0,\infty):\qquad
                 &G_N(x)\longrightarrow
                        \frac{(\mathfrak c u)^2 g(u)}{1+(\mathfrak c u)^2},\\
   x\to0,\quad Ux\to0\ \text{or}\ \infty:\qquad
                 &G_N(x)\longrightarrow 1 .
 \end{aligned}                                                       \tag{9}
$$
Indeed in the second and third lines $N^4 R_\alpha(\rho^2 x)\to0$ by Large boxes (12) including $x^3|\log x|$. The bounds on $H_N$ give the middle transform by dominated convergence. For the endpoints use $A_N=O(Ux)$ at zero and $D_N(Ux)=O((Ux)^{-1})$ at infinity in the notation there.

Here is an elementary estimate for (8). Write $h'=|S|$. The product over $S$ is at most the one over the first $h'$ eigenvalues. By (2) and Squark spectra (9), before the factor $(a_N')^{-2h'}$ its integral on the event is at most
$$
  C t^{p_{h'}}(1+|\log t|)^{r_{h'}-1},\qquad
  p_{h'}=\min_{j\le i\le c}\{A_i-2\min(h',B_i)\},\quad
  r_{h'}=\#\{\text{minimizers}\}.                                \tag{10}
$$
To see this use $x_c=R=s_c$. Each of the first $\min(h',B_i)$ masses contributes the inverse square of $x_i$ up to bounded factors. Thus the exponent **plus one** of $x_i$ is $A_i-2\min(h',B_i)>0$. The event implies $\prod_{i=j}^c x_i\le C t$. On $R\le1$ put $u_i=-\log x_i$. Integrate the $r_{h'}$ coordinates with minimal rate over their sum $s$, with simplex factor $s^{r_{h'}-1}/(r_{h'}-1)!$. Every other rate has a strict gap, so integrating those variables costs a fixed constant after extracting the bound. On $R>1$ use the factor $e^{-bR^2}$ and the same argument on the remaining variables. If $j=c$ the event excludes that region for small $t$. At any **fixed** $N$ this estimate is sharp up to constants for the ordered subset of size $h'$. Take all $x_i\le1/2$, $|z|\le1/2$ if present and $R\le1/2$ so that $W$ is bounded below, and use $\prod_{i=j}^c x_i\le b_2^{-1}t$. Fixed shifts of the log coordinates preserve the orders.

For $h'\le B_j$ the minimum in (10) is unique at $j$. On rescaling the first $j$ variables, the bound needed for integration of $t^{2h'}\prod_{l\in S}\lambda_l^{-2}$ is $C\prod_{l\le h'}v_{j(l)}^{-2}$ by (2), with $j(l)$ given by (1) at $l$. It is integrable against $L_j$ on bounded sets by the same strictly positive exponents through $j$. The complement has the integrable bound of section 2, now with Gaussian tail in $w_{c-j}$. For fixed $v,w$ the scaled product vanishes if a selected eigenvalue lies above $B_j$, and otherwise converges by (3). For $Ut\to\gamma>0$ the terms $h'>B_j$ are negligible relative to $t^{A_j}$ because $2h'+p_{h'}>A_j$. This follows at $i=j$ from $h'>B_j$ and at larger $i$ from $A_i>A_j$. Summing the remaining terms recombines the middle line of (9) into $g$ for each small mass. This proves (6), with the same argument for infinity. The endpoint $\gamma\downarrow0$ follows by domination using $g(x)\le C(1+x^{-2})$ and $I_{jk}[\Pi_j^{-2}]<\infty$.

For $Ut\to0$, among $h'\le B_j$ only $S=\{1,\ldots,B_j\}$ contributes to the first equivalent in (7). The last line of (9) gives its coefficient $D_j$. We show that the intermediate integer sizes $B_j<h'<d$ can be discarded relative to the sum in (7). Put $z_0'=\log U/\log(1/t)\in[0,1]$ eventually, and
$$
              E_i(z_0')=C_i+2z_0' B_i .
$$
In (10) the candidate at an index $i$ including the power of $U$ has exponent in $t$
$$
       E_i(z_0')+
       \begin{cases}
          2(1-z_0')(B_i-h'),&h'<B_i,\\
          2 z_0'(h'-B_i),&h'\ge B_i .
       \end{cases}                                                \tag{11}
$$
For $j<i<c$, $E_i(z_0')$ exceeds the lesser of $E_j,E_c$ by a fixed positive gap uniformly over $[0,1]$. Indeed $A_i-B_i$ is increasing affine in $i$ (check the four rows), while $B_i$ is strictly convex increasing for $i\ge j$. For $z_0'<1/2$ use strict concavity of $E_i$ in $i$, and for $z_0'\ge1/2$ use strict increase. Then use compactness. The candidate at $c$ for $h'<d$ also has a positive uniform gap, by the added term if $z_0'<1$ and $A_c>A_j$ at $1$. Hence if any of these indices realizes the minimum in (10), the logarithms there are harmless. If only $j$ does, there is no logarithm and the gain $U^{-2(h'-B_j)}$ suffices. This proves the assertion for the intermediate sizes. The same argument removes the full subset when $j<c$ and $C_c>C_j$.

When $C_c<C_j$ the full subset has a unique minimum at $c$, by strict concavity of $C_i$. Scale **all** entries by $t$ and the shift with them. The limiting integral after the factor $(a_N')^{-2d}t^{C_c}$ is $D_c'$ by (9). For domination integrate the rescaled $R$ up to $1/\lambda_k(y)$, using (2). Among $i<c$ the new exponents plus one are $C_i-C_c>0$ for $i\ge j$ and $C_i>0$ for $i<j$. Thus the dominator with all $G_N$ bounded by a constant is integrable. The case $j=c$ was already handled by scaling the first $j$ entries.

## 5. A tied power

Suppose $j<c$ and $C_c=C_j$. Strict concavity gives $C_i>C_j$ at every intermediate index. For the full subset set $s_{\le j}=tv$, $b=th$ if present, and $s_{>j}=Rw$ with $w_{c-j}=1$. After the factor $t^{C_j}$ the remaining radial measure is $dR/R$ by the equality of the exponents. A bound for the rest of the integrand is
$$
    C\,\mathbf1_{v_j\le b_1^{-1}}\,L_j(v,h)\Pi_j(v)^{-2}
               L_{>j}(w)\Pi_{>j}(w)^{-2}\,e^{-bR^2}.               \tag{12}
$$
Indeed use (2) on the first $B_j$ masses and (2) at $(0_j,w)$ for the remaining ones, or use monotonicity for the latter. The $w$ integral is finite since the exponents plus one on its adjacent ratios are $C_{j+i}-C_j>0$ for $1\le i<c-j$. These are obtained by counting the additional $B_{j+i}-B_j$ positive roots scaling with the first $i$ entries of $w$. The region $R>1$ costs $O(1)$ after the extracted factor, and so does $R<t$ by scaling all entries by $t$ on the bounded domain.

On $t\le R\le1$ put $R=t^s$ with $0<s<1$, extracting $\log(1/t)$. At fixed $s$ the two blocks separate by (3) with parameter $t/R$. The $G_N$ for the first block tend to one. Along any subsequence take a further one with $\log U/\log(1/t)$ converging in $[0,1]$. Except at that one limiting value of $s$, $UR$ tends to zero or infinity, and all remaining $G_N$ tend to one too. Dominated convergence with (12) gives precisely $D_{\log}$ independently of the subsequence. This proves (7).

The phase distinction in (7) already has small examples. In $SU(3)$ with $f=5$ the lightest squared mass has $A_2=13$, $C_2=7$, $C_3=6$. The power $13$ first changes at order $1/U$, and the two small-threshold terms have comparable size at order $U^{-10}$. In $U(3)$ with $f=5$ we have $C_1=C_3=3$, so a logarithm enters the second term. The examples concern different gauge groups with the same pair count.

## 6. Fixed boxes and the critical angular law

At fixed even $N$, $n>3d$, or for the unit-section law at $n=3d$, use respectively
$$
               m=c,\qquad m=c-1 .
$$
For the unit section interpret $\lambda_k$ as a mass square **at unit norm**. If $j>m$, possible only there, (2) gives a positive lower bound. Otherwise set
$$
       p=\min_{j\le i\le m} C_i,\qquad
       J=\{i\in[j,m]:C_i=p\},\qquad r=|J|.
$$
For these laws, separately,
$$
      \Pr\{\lambda_k\le t\}\sim
                      C\,t^p\log(1/t)^{r-1},\qquad 0<C<\infty.     \tag{13}
$$
Only the endpoints $j,m$ can minimize. In particular a fixed-box inverse moment of order $p$ diverges even if the corresponding limiting moment in (4) is finite. The statement is about the mass in the first-limit distribution, with the same scaling by $\rho$ as above when $n>3d$.

Here are a proof and a formula for $C$. In the first case use Squark spectra (9) on $Z$ with $x_c=R$, absorbing the factors $\prod_l F_N(\rho^2\lambda_l)$, $W/D^2$ of that note and every normalization into $\mathcal A$. In the second use the middle integral (11) there, taking $R=(\kappa\sum y_i)^{-1}$ in the mass only. Thus the probability density is
$$
                   \mathcal A(x,z)\prod_{i=1}^m x_i^{C_i-1}
$$
against $d^mx\,dz^\delta$. The factor $\mathcal A$ is continuous on the finite closed faces in these coordinates. It is strictly positive when all ratios are less than one, $|z|<1$ if present, and $R$ is finite. In the first case it also has Gaussian decay as $R\to\infty$ at fixed $N$.

Put $\Psi=\lambda_k/\prod_{i=j}^m x_i$. It is bounded above and below by positive constants by (2). With the variables outside $J$ in their interiors, let $\mathcal A_0,\Psi_0$ denote the limits at $x_i=0$ for every $i\in J$. The latter limit exists even when several scales vanish together. Indeed put $l=\min J$. In units $s_j=1$, the first $l$ entries are fixed, and if $l<c$ the others are at least a quantity tending to infinity. The mass compressed to the kernel of those large entries is the size-$l$ form. The large form has zero coupling to that kernel and is bounded below on its complement by a constant times the smallest large entry. The Schur argument of (3) now gives the same limiting low spectrum regardless of ratios among the large entries. For $l=c$ use homogeneity. In the unit-section formula multiply by the limiting $R$ to obtain $\Psi_0$.

In these conventions the equivalent in (13) has
$$
             C=\frac1{p(r-1)!}
              \int\mathcal A_0\Psi_0^{-p}\,
                        dz^\delta\prod_{i\notin J}
              x_i^{C_i-1-p\mathbf1_{i\ge j}}\,dx_i .              \tag{14}
$$
For clarity, if $R$ is a minimizing variable in the first case, the contribution $R>1$ has smaller order by removing one minimizing log in (10). When it was the unique minimizer, all other exponents on the event have a strict gap or the event is empty there. Now take the $r$ logarithmic variables $u_i=-\log x_i$ for $i\in J$. Disintegrate by their total $S$ with normalized uniform fractions on the simplex and factor $S^{r-1}/(r-1)!$. For fixed other ratios put $B=\prod_{i\ge j,\ i\notin J}x_i$ through $m$, and set $S=\log(B/t)+w$. The cut becomes $w\ge\log\Psi$. At interior fractions and fixed $w$ every minimizing variable tends to zero. After division by $t^p\log(1/t)^{r-1}$ the $w$ integral gives $\Psi_0^{-p}/p$ from $e^{-pw}$, with the fixed factor $B^{-p}$. For domination $w$ is bounded below, and the residual simplex power is at most $C(1+|w|+\log^+B)^{r-1}$. The other ratios have strict positive exponents plus one after inserting $B^{-p}$, and $R$ has Gaussian decay if unbounded. This proves (13)–(14).

For example at equality in $U(2)$ with $f=3$ one has $j=1$, $p=1$ for the first mass. Its **exact** unit-section distribution on $0\le t\le1/2$ is $1-(1-2t)^3$. Indeed $R=(2(1+x_1))^{-1}$, $\lambda_1=x_1/(1+x_1)$ and the ratio density is proportional to $(1-x_1)^2/(1+x_1)^4$. At equality in $U(4)$ with six pairs the first mass has $C_1=C_3=3$ and hence an extra logarithm. These statements do not reinstate a finite physical mass on the critical four-space trajectory of [Higgs fields](higgs_fields.md), where the radial logarithmic scale must also be used.

## 7. A scalar formula for the first transition

At the first block all its roots agree. Thus (6) divided by the right side of (4), for every $k\le m_*$, has limiting ratio
$$
     \mathcal R_{\alpha,m_*}(\gamma)
             =\alpha\int_0^1 x^{\alpha-1}
                                  e^{2m_*D(\gamma x)}\,dx .        \tag{15}
$$
Indeed the small-block conditional mass square with upper cut one has probability $x^\alpha$ below $x$ by homogeneity. Since $H>0$, this ratio strictly decreases to one. Multiplying (15) by $(\mathfrak c\gamma)^{2m_*}$ gives the limit $\alpha/(\alpha-2m_*)$ at zero. At infinity
$$
   \mathcal R_{\alpha,m_*}(\gamma)-1\sim
          \alpha\,\gamma^{-\alpha}
               \int_0^\infty z^{\alpha-1}(e^{2m_*D(z)}-1)\,dz .
$$
The integral converges at zero by $C_{j_*}>0$, and at infinity since $D(z)$ decays faster than every inverse power by the Poisson estimate $H(t)\le C t^{-2}e^{-1/(4t)}$ near zero. This limit is for the **function** in (15), with no uniform error estimate of this order in (6).

For evaluation the small factor $I_{j_*1}[1]$ in (5) equals $2^{-\alpha}/\alpha$ for $U$, $1/\alpha$ for $USp$ and $2/(\alpha(a+1))$ for $SO,O$. For the third use $u=v_1/(v_1+v_2)$ and integrate $(1-2u)(u(1-u))^a$ on $[0,1/2]$. For $SU$ put $r=f-c$ and use
$$
    I_{21}[1]=\frac{1}{2\alpha!}
          \sum_{p,q=0}^r {r\choose p}{r\choose q}
                    (r+p)!(r+q)!(2+2r-p-q)! .                    \tag{16}
$$
In fact $x=v_1-h$, $y=v_1+h$, $z=v_2-v_1$ are nonnegative with $x+y+z\le1$ and Jacobian $1/2$ in the original measure. Expand $z^2(xy)^r(x+z)^r(y+z)^r$ and integrate monomials on that simplex. Formula (16) checks the shift volume without diagonalizing the trace restriction.

See [the exponent and crossover calculator](light_vectors.py) and [its checks](check_light_vectors.py).
