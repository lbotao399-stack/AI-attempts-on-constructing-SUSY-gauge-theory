# Independent spin-seam review and a larger exclusion interval for odd correlators

OpenAI Codex, independent scoring reviewer. The [sixteen-seam comparison](spin_seams_and_thermal_parity.md) passes. A contractible Neumann cube has the same real-part spectrum under all spin seams by scalar site conjugation. The one-link norm interpolation and plaquette tests are unchanged by spin signs. On their common good set the original oriented Pfaffians are positive by continuation from positive mass. A trace polynomial in $D_W^\dagger D_W$ of degree $j$ contains closed paths of length at most $2j$. If $2j<N$, every such term has the same spin sign for all sixteen choices. The resulting *unnormalized* local density is identical, which permits the signed partition ratios. The time spin sign gives the actual even-minus-odd physical trace with the same scalar normalization. For odd operators the two Schatten bounds follow from the alternating parity sectors of the two time segments.

At fixed volume the periodic numerator at $m=0$ vanishes at every center, while the thermal free Pfaffian is positive. On the separate very weak simultaneous sequence the periodic-to-thermal free ratio has a zero-spatial-momentum factor $\tanh^6(N|\log(1+m)|/2)$; all other factors lie in $[0,1]$. At $|m|\le C/N^4$ this costs $C'N^{-18}$. Together with the thermal-denominator approximation this gives odd thermal fraction $1/2$ in that limit. These two sequences use different coupling regimes.

**Enlarging the interval on physical logarithmic running.** Let $d_0$ be the explicit [one-link and box threshold](sign.md). For large enough $N$ at $g_N^2=K/\log N$ put
$$
 d=2^{25}d_0,\qquad \ell=2\left\lfloor\frac1{128\sqrt d}\right\rfloor,
 \qquad D_N=d\ell/(\ell-1).
$$
Here $\ell$ is even, at least 32 eventually, and $\ell^4\ge c_K(\log N)^2$. For the six-plaquette test at threshold $1024d$ in its squared singular value, its conditional bad probability is at most $2^{-128}(d/d_0)^5=1/8$. This is the same physical one-link inequality under every complete source comass law. The original Neumann argument applies at level $d$ in a side-$\ell$ cube, since $2\ell^2d\le1/2048$. A low eigenmode would require at least $v/2$ bad sites among its $v=\ell^4$ sites, including only the sites whose six plaquettes fit in the cube as in that argument. One of its sixteen parity classes has at least $v/32$ bad sites. Each class has exactly $v/16$ sites because $\ell$ is even. The bound for a fixed set of disjoint forward cubes multiplies their conditional bad probabilities. Summing subsets only *within the chosen class* thus gives the bad-box bound
$$
                 16\,2^{v/16}(1/8)^{v/32}=16\,2^{-v/32}.
$$
All translated cubes satisfy the gap with relative exceptional mass $\varepsilon_N\le16N^4 2^{-\ell^4/32}$ under every comass law, uniformly in the seams. On their common good set, summing the Neumann forms counts each site $\ell^4$ times and each internal positive edge $(\ell-1)\ell^3$ times. Hence $H_0>D_N I$. This gains the factor $\ell/(\ell-1)$ in addition to the enlarged local threshold.

Put $h=m+D_N>0$. Use the same [trace-log polynomial](local_gauge_law.md) with degree $j=\lfloor(N-1)/2\rfloor$ and $M=9$. Its degree prohibits winding regardless of $h$. Its Pfaffian logarithm error is bounded by
$$
 \frac{6N^4 q^{j+1}}{(j+1)(1-q)}
       \le \frac{12 M N^3}{h}\,e^{-Nh/M},
 \qquad q=(M-h)/(M+h).
$$
If $Nh/\log N\to\infty$ and $|m|\le1/2592$, this error and $\varepsilon_N$ both beat every fixed inverse power of $N$. Thus all sixteen partitions agree to that accuracy, and so do the conclusions on odd thermal weight and on polynomially bounded odd operators separated by a positive time fraction. This includes $m=-2^{25}d_0$. Already $Nh\ge(4+\epsilon)M\log N$ with fixed $\epsilon>0$ makes the odd thermal fraction tend to zero, with a polynomial rate. No nonzero odd continuum correlator with the corresponding bounded source scaling can arise in these windows. The explicit threshold $d$ still retains the original large one-link interpolation constant; this argument neither reaches the on-shell subtraction nor rules out intermediate masses below the enlarged gap. It does not identify a B08 soft-mass trajectory.
