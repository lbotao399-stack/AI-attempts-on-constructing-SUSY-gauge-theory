# Nearly traceless plaquettes on the submitted pure Wilson refinement

Fix one physical box of the submitted $SU(2)$ Wilson family. Write $N$ for its linear side in fine sites and $\beta$ for its actual bare Wilson stiffness, so $\beta/\log N\to11/(3\pi^2)$ on that box. Set $q_p=\operatorname{tr}_{\mathbf2}U_p/2$. For every fixed $d>0$ satisfying
$$
 d<4-\frac{11}{3\pi^2}\left[1+20\bigl(1-\cos(\pi/8)\bigr)\right]
$$
the probability that every elementary plaquette has $|q_p|>N^{-d}$ tends to zero. Its upper bound is $\exp(-N^a)$ for each fixed positive $a$ strictly less than the difference between the right side and $d$, at sufficiently large $N$. Conversely, if $d>4$ the probability that any elementary plaquette has $|q_p|\le N^{-d}$ tends to zero. Consequently the maximum adjoint plaquette chord converges to its group-theoretic maximum two despite convergence of each fixed plaquette to the identity. These statements use only the actual matched bare stiffness of the [October running law](../../october/selected_lattice_curvature.md).

**Four conditional links.** Given the exterior of the four oriented links of one face, their prior is product probability Haar. Only 21 plaquette terms vary for $N\ge4$: the central face and five further distinct faces per edge. Each of those twenty faces meets exactly one of the four links. Let the four internal links initially maximize their conditional Wilson density $w$. Express them in the orientation of the central boundary, $U_1,U_2,U_3,U_4$, and put $P=U_1U_2U_3U_4$. For a unit Pauli direction $n$ orthogonal to the imaginary quaternion vector of $P$, and a sign chosen jointly for the four links, replace $U_j$ by
$$
 (U_1\cdots U_{j-1})^{-1}\exp(\pm i\theta n\cdot\sigma)
       (U_1\cdots U_{j-1})\,U_j.
$$
Every prefix on the right is evaluated in the initial configuration. The new ordered product is $\exp(\pm4i\theta n\cdot\sigma)P$. At $\theta=\pi/8$ its normalized real trace is zero for either sign. For each exterior face its real trace averaged over the two choices equals its original trace times $\cos\theta$, since the single varied fundamental matrix or its inverse is linear in $\cos\theta$ and $\pm\sin\theta$. Thus at least one sign has conditional density at least
$$
 \max w\,\exp[-\beta(1+20(1-\cos(\pi/8)))] .
$$
The factor one is the greatest possible loss of the central real trace. The twenty other traces are bounded above by one; no smooth exterior assumption enters.

Around the resulting traceless configuration use three of the four links and their ordered product $P'$ as independent Haar coordinates. Take angle balls of radius $v=1/[100(1+\beta)]$ for the three links. For $P'$ take a fundamental angle within $\min(v,\varepsilon)/2$ of $\pi/2$, and its unit imaginary axis within spherical distance $v$ of the center axis. The Haar mass of this set of four links is at least $c v^{11}\min(v,\varepsilon)$, by the quaternion density $\sin^2\alpha\,d\alpha\,dn$. Its normalized central trace has modulus at most $\varepsilon$. All four links, including the solved last one, stay within $C v$ of their constructed centers. Every affected plaquette trace changes by at most $C v$, so the conditional density loses only a fixed factor in this last neighborhood. The conditional normalizer is at most $\max w$. This proves the uniform lower bound $c v^{11}\min(v,\varepsilon)e^{-\beta[1+20(1-\cos(\pi/8))]}$ for the conditional probability.

A fixed positive fraction of all elementary faces has disjoint four-edge sets, for instance one fixed orientation with both of its base coordinates even, omitting wrapping faces. Conditional on the exterior of any one such set, the other face events are measurable. Iteration therefore bounds the probability of no success by $(1-p)^{cN^4}$ with $p$ the last conditional lower bound. Insert $\varepsilon=N^{-d}$ and the submitted stiffness to get the first assertion. For the reverse estimate the pure one-link conditional is a quaternion Wilson density proportional to $\exp(t\langle a,U\rangle)$ with $0\le t\le6\beta$. Its maximum relative to Haar is bounded by $C(1+t)^{3/2}$, from the angle ball of radius $(1+t)^{-1/2}$ about its maximizer. Under Haar the slab of real trace bounded in modulus by $\varepsilon$ has mass at most $C\varepsilon$. A union over $6N^4$ faces proves the reverse bound.

For the adjoint chord use exactly $\|I-\operatorname{Ad}U_p\|=2\sqrt{1-q_p^2}$. The [fermionic comparison](fundamental_admissibility_window.md) keeps the actual Wilson–Majorana source measure on its proved mass interval. The exponent above is a sufficient pure-law exponent; the exact distribution of the smallest trace is not determined here.
