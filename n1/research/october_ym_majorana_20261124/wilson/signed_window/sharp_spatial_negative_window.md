# A larger signed interval with a dynamical odd-sector gap

On the original $N^3$ spatial torus with $\beta=4\log N/K$, $K>0$, fix any
$$
            0\le b < \frac{1}{1024\cdot1350e}.
\tag{1}
$$
For all sufficiently large $N$, uniformly in $-b/\beta\le m\le0$, the physical even ground energy lies below the entire odd sector by at least $c_b/\beta$ in fine transfer units, for some $c_b>0$. The odd thermal trace fraction satisfies $p_-(n;m)\le C_b N^3\beta e^{-c_b n/\beta}$ for all $n\ge3$. On the cubic spacetime torus the signed-normalized comasses of the original $2k$-gluino source tensors are at most $(C_b\beta)^k/[ (1-\varepsilon_N)(1-2\varepsilon_N)]$ with $\varepsilon_N\le N^4 e^{-c_K(\log N)^{3/2}}$. In particular (1) includes constants beyond the earlier sufficient signed window $2^{-3/5}/(2304\cdot1350e\,6^{1/5})$ of the [five-mode calculation](five_mode_link_window.md).

**Spatial constant.** Use its one-link cap density $D_*(\beta)$, with $D_*(\beta)/\beta\to1350e$, and set $d=\min(2^{-22},1/(1024D_*(\beta)))$, $L=\lfloor(64\sqrt d)^{-1}\rfloor$. The rank-four variable skew coefficients giving the five Fourier modes use only the hopping on the varied link and hold for arbitrary fixed scalar site masses, also in the forced-box conditional comparison below. Use the proof of the [three-axis Neumann bound](spatial_slice_neumann_gap.md) with $h^2=128d$. A low-energy box of volume $v$ yields the same scalar variance at most $1/2048$. Since $\sqrt v\,\bar f\ge31/32$, there are at most $v/98$ sites with $f_x<3/(4\sqrt v)$. Since $\sum_x s_x^2 f_x^2\le32d$ on interior sites, at most $4v/9$ interior sites with $f_x\ge3/(4\sqrt v)$ can have $s_x>h$. The interior fraction is at least $(31/32)^3$. Consequently at least $3v/8$ sites satisfy $s_x\le h$, by $(31/32)^3-1/98-4/9>3/8$.

Each test has, conditionally outside its three private spatial bonds, probability bounded by
$$
               3[(9/4)h^2D_*(\beta)]^2\le243/1024<1/4.
$$
Within each coordinate parity class its forward cubes are disjoint. If $X$ counts the successful tests at interior vertices of a class containing $q$ sites in total, extend the indicator by zero at noninterior sites. Successive conditioning gives $\mathbb E 2^X\le(5/4)^q$, also after conditioning outside the box. If at least $3v/8$ sites pass, some class has $X\ge3q/8$. Each parity class has $q\ge(31/32)^3v/8>v/9$. Hence the low-box probability is at most
$$
             8[(5/4)2^{-3/8}]^{v/9}\le e^{-c v}
$$
for a fixed $c>0$ at large $L$. This applies to the original absolute vacuum or full comass and the positive forced comparison conditional in the [rare-box proof](rare_spatial_boxes_negative_gap.md); every other box flag there depends only on exterior links.

**Fixed fractions of this threshold.** Given $b$ in (1), choose a fixed $\eta<1$ with $b<\eta/(1024\cdot1350e)$, so $m\ge-\eta d$ eventually. In the auxiliary comparison add $d$ to all sites of every bad box as before. On every history $H=\operatorname{Re}D\ge(1-\eta)dI$ and $H\ge W_s-\eta dI$, also throughout the forced comparison on a good target box. The convex combination with weight $(1-\eta)/2$ on the latter inequality gives
$$
                 H\ge \tfrac{1-\eta}{2}(W_s+dI).
$$
The spatial resolvent diagonal bound in (4) of the [rare-box proof](rare_spatial_boxes_negative_gap.md) bounds the log-Pfaffian cost of forcing a good target box by $C_\eta d v$. The polynomial forced bad probability is at most $e^{-cv}$ by the preceding class estimate. Thus the positive comparison history has $\mathbb E V_{\rm bad}\le M e^{-cL^3/2}$ for all large $N$, $M=N^3$. The determinant winding bound, the parity-preserving Fock operator comparisons and Jensen's inequality from that proof now give
$$
 p_-(n;m)\le\frac{6M(1+m+d)}{m+d}
       \exp[-n\{\log(1+m+d)-12dM e^{-cL^3/2}\}].
$$
Since $m+d\ge(1-\eta)d$ and $M e^{-cL^3/2}\to0$, this proves (1)'s thermal and ground consequences. These estimates compare the original odd trace with the original full physical denominator.

On the cubic torus, the probability of any bad box under any of the original absolute comass laws is at most $N^4e^{-cL^3}$ by the same box estimate and a union bound. On its complement the original Wilson operator has real part at least $m+d$, and its positively oriented Pfaffian times the inverse Wick polynomial therefore gives a $2k$-row comass at most $|\operatorname{Pf}|(m+d)^{-k}$. The complement carries at least $1-\varepsilon_N$ of each comass law's own integral. The signed partition is at least $1-2\varepsilon_N$ times the absolute vacuum integral, by positivity on the common good event. These two inequalities prove the source estimate stated above, including at negative masses outside the previous sufficient interval. Identifying a zero of the interacting physical Ward mass at more negative masses remains a separate condition.
