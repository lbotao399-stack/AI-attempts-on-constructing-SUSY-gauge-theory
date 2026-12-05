# The sign of the two-spin Ward determinant on invariant subsets

Issue #305. Li Botao, human operator. OpenAI Codex, calculation and internal review. Input main `2a9ced296e7f9d37f23789c549d68f7b538ed243`. Use the [original two traces and centered time difference](ward_mass_response.md) at zero bare mass. For every $6\mid N$, $N\ge6$, there are two translation- and gauge-invariant open sets of positive weight for every $\beta>0$. Restricting the original measure to one of them and dividing by its own partition gives $\delta<0$. The other gives $\delta>0$. The numerator vanishes on each. The sign concerns a product of two separately integrated readings.

## Links and clovers

Take spatially constant links $U_2=U_3=U_4=1$ and $U_1(j)=\exp(\theta_j T_3)$ at time $j$, where $T_3=-i\sigma_3/2$. Choose an integer $k$ nearest $N/4$ among those congruent to $1$ modulo three for the first field and to $2$ for the second. At a tie choose the smaller integer. Put $\theta=2\pi k/N$. At $N=6$ the two choices are $1,2$. For $N\ge12$ the distance to $N/4$ is at most $3/2$, so $\pi/4\le\theta\le3\pi/4$. That interval also contains the two angles at $N=6$. Starting at $\theta_0=0$, take
$$
 \theta_{j+1}-\theta_j
 =2\arcsin\!\left[h\sin((j+\tfrac12)\theta)\right],
 \qquad \frac1{8000}<h<\frac1{4000}.
$$
The terms at $j$ and $N-1-j$ cancel exactly, hence $\theta_N=0$. Every fundamental plaquette chord is bounded by $\arcsin h<2h<1/960$. This is inside the [strictly positive collar](quantitative_normalization.md). The single electric clover in the $41$ plane has real color coefficient
$$
 f_j=\sin[(\theta_{j+1}-\theta_j)/2]+\sin[(\theta_j-\theta_{j-1})/2]
     =2h\cos(\theta/2)\sin(j\theta).
$$
Each orientation of the clover contributes twice to these two sines with the factor $1/8$ in the source. The full Pfaffian is real analytic in $h$ on $|h|<1/4000$ by the Wilson-kernel collar gap and analytic matrix functional calculus. It is positive at $h=0$ by the finite antiperiodic free gap. Its real zeros in this interval are isolated. The union of these sets of zeros over both choices and all $6\mid N$ is countable. A single $h$ in the indicated interval therefore gives a positive massless Pfaffian at every constructed field. This argument supplies no common lower bound for those Pfaffians.

## Physical traces

The clovers select only color three at both endpoints. The neutral adjoint field sees identity links. The spatial sum of the sink selects zero spatial momentum with coefficient one. With $p$ running over the antiperiodic temporal momenta, the literal free operator in this subspace is $D(p)=(1-\cos p+i\gamma_4\sin p)/2$. Its inverse minus its onsite contact is $-i\gamma_4\cot(p/2)$. For $r=e^{ip}$ one has $r^N=-1$ and
$$
 -i\cot(p/2)=\frac{r+1}{r-1}
 =1-\sum_{\substack{0\le l<N\\\mathrm{geometric\ series}}} r^l .
$$
At any time separation $1\le s<N$ the average of this expression times $r^s$ over those $N$ frequencies equals one. Only the term $l=N-s$ contributes, with $r^N=-1$. Temporal translations of the probe use the antiperiodic continuation of the sink whenever it crosses the seam.

The ordered covariance of two original gluinos at this spatial momentum and separation is $-\gamma_4 C^{-1}$. Write $\Gamma=\gamma_4\gamma_1$ for the spin factor of this electric $\chi$. Then $\Gamma^T C=-C\Gamma$, $\Gamma\gamma_4\Gamma=\gamma_4$ and $\gamma_1\gamma_4\Gamma=1$. Inserting the two spin traces gives $4 f_j f_{j+t}$ for $c_2$ and $4 f_j(f_{j+t+1}-f_{j+t-1})/2$ for $\tau_1$ with probe at $j$. Here the values are divided by the full background Pfaffian. The corresponding conditional determinant has to be formed after the gauge integrations.

Since $0<k<N/2$, the average of $e^{2ij\theta}$ over $0\le j<N$ vanishes. The uniformly translated readings are exactly
$$
 \frac{1}{N}\sum_{\substack{0\le j<N\\\mathrm{probe\ translations}}}4 f_j f_{j+t}
 =2[2h\cos(\theta/2)]^2\cos(t\theta)
 =-[2h\cos(\theta/2)]^2 ,
$$
$$
 \frac{1}{N}\sum_{\substack{0\le j<N\\\mathrm{probe\ translations}}}
  2 f_j(f_{j+t+1}-f_{j+t-1})
 =-2[2h\cos(\theta/2)]^2\sin(t\theta)\sin\theta .
$$
At $t=N/3$, $\sin(t\theta)=\sqrt3/2$ for the first choice and $-\sqrt3/2$ for the second. In particular the first reading is negative on both orbits and the second has opposite signs. At $N=6$ the two pairs of translated readings are $(-3h^2,-9h^2/2)$ and $(-h^2,3h^2/2)$.

## Integration

On the full invertible open set evaluate each reading at fixed links by the original two-row cofactor divided by the full background Pfaffian. Average each reading over all spacetime translations of its source pair, with the thermal continuation just specified. These two continuous, gauge-invariant functions agree with the displayed values on the corresponding orbit. Take the open intersection where the vacuum weight is positive, the first function is less than half its negative orbit value and the second has the sign of its orbit value and magnitude exceeding half that value's absolute value. This intersection is invariant under translations and site gauge transformations. It contains the orbit and has positive Haar measure. Every Wilson factor is positive, so it has positive joint mass for every finite $\beta>0$.

After normalizing on the intersection, translation invariance identifies each fixed-probe reading with the integral of its translation average. On each set the two original readings therefore retain their specified signs. By the massless axial identity $c_1=\tau_2=0$,
$$
 \delta=-c_2\tau_1<0 \quad(k=1\bmod3),\qquad
 \delta=-c_2\tau_1>0 \quad(k=2\bmod3).
$$
In fact on either restricted ensemble
$$
 |\delta|>\frac{\sqrt3}{4}[2h\cos(\theta/2)]^4\sin\theta
 \ge \frac{\sqrt6}{8}[2h\cos(3\pi/8)]^4 .
$$
The volume-independent number bounds the restricted normalized determinant. The two patch probabilities and the complementary contributions to the two unrestricted integrals are unknown. The opposite signs rule out a fieldwise sign argument for $\tau_1$, even after translation averaging.

[Exact finite checks](check_ward_mass_response.py)
