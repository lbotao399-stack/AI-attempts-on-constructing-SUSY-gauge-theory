# Direct signed normalization for all source degrees

Li Botao with OpenAI Codex, Wilson–Majorana B08/C14, [Issue 15][issue]. At period $3\mid N$, $V=N^4$, keep the original thermal spin seam and $\beta=4\log N$. Write $p_m$ for the oriented charge-normalized Pfaffian of $CD_m$. Write $H_d$ for the product of $\max(d,\sigma)$ over the $6V$ singular pairs of $D_m$, each singular value $\sigma$ taken once per pair. For $d=N^{-2/3}$ and $m\ge-d$ in the bare cap, the original signed partition $Z_m$ obeys
$$
 1\le Z_{\rm clip}(d)/Z_m\le 1+e^{-c N^{4/3}\log N},\qquad
 Z_{\rm clip}(d)=\int H_d e^{-\beta E}\,dU .                          \tag{1}
$$
Here $E$ is the Wilson plaquette energy, $dU$ product Haar probability, and $c>0$ is independent of the mass and all sufficiently large admitted periods. The same proof gives $1+e^{-cN^4\log N}$ for $d=1/(2N^2)$ and $m\ge-d$. There is a direct derivation from the one-link conditional estimate.

## Passing from polynomial marks to the clipped vacuum

For each fixed degree $2j$ and orthonormal ordered system of source rows, the undivided coefficient is a linear combination of complementary Pfaffian minors in the position basis. A link occurs in the two hopping blocks joining its two endpoints. Only the $24$ spin-color coordinates at these endpoints participate. In each matching a hopping entry on this link uses two of those rows, all matching edges being disjoint. There are at most twelve such entries, each quadratic in the fundamental quaternion coordinates. Thus the degree in a given link is at most $24$ for **all** minors, degrees and constant frames. This argument is unaffected at zeros of $p_m$.

The charge matrix is unitary. Unitary skew congruence and the norm of a complementary exterior coefficient give $H_d$ as the maximum, over all $j$ and these frames, of $d^j$ times the absolute coefficient. For the upper bound use the complementary minor on an orthonormal complement, whose Pfaffian modulus squared is its determinant modulus; compression bounds it by the product of the largest $12V-2j$ singular values. The complementary frame in the skew singular basis attains equality. This includes the zeroth and top coefficients. [Physical cofactor formula][source]

For a single link with the exterior fixed, the [polynomial one-link estimate][link] bounds $|f(U)| e^{s x}$ by
$$
 C_{24}(1+s)^{3/2}e^{-s(1-x)/2}\int |f|e^{s x}\,dU
$$
for every scalar polynomial of degree at most $24$. Here $0\le s\le6\beta$ and $x$ is the real staple coordinate. Complex polynomials obey the same bound by taking the real part after a phase rotation at the evaluation point. At that point choose a maximizing constant frame and degree for $H_d$. The right hand integral of its weighted scalar coefficient is at most the integral of $H_d$ on this fiber. Hence the same conditional density bound holds for $H_d$ itself. No derivative of the maximizing frame, norm of its coefficient vector, or covering of the space of frames occurs. Integrating over the stabilizer circle yields the $C_{24}(1+\beta)$ bound for an adjoint-transported direction in the [marked kinetic proof][kinetic].

The coarea, tree, and net arguments in the latter proof use only this conditional direction density. They give the original four-dimensional tail with the clipped weight. If $\lambda_{\min}(W)>2d$ for the four-dimensional Wilson half-Laplacian $W$, then $\operatorname{Re}D_m>dI$, its normalized Pfaffian is positive, and all singular values exceed $d$. On this set $H_d=p_m$. On every other field $0\le H_d-p_m\le2H_d$. Write $q_4$ for the following bound on its exceptional probability under $H_d$:
$$
 q_4=C V(2d)^{-1}
       \exp\!\left[-c\min(V,(2d)^{-2})
                    \log\frac1{C(1+\beta)2d}\right] .
$$
For sufficiently small $2d$ and $C(1+\beta)2d\le1/2$ the conditional kinetic theorem gives this inequality. Integrating $H_d-p_m$ yields $Z_m\ge(1-2q_4)Z_{\rm clip}(d)$. Substituting the two stated choices of $d$ proves (1) and the second bound. At $d=b/\beta$ for a sufficiently small fixed $b>0$ the same argument gives $1+e^{-c_b\beta^2}$. The earlier [angular clipping theorem][source] treats the explicitly larger negative-mass window $b<77/100$ with its own clip and constants.

## An integrated bound for the entire retained source polynomial

Let $\Phi$ be the product of the smooth spatial multipliers in the [positive transfer construction][slice] at the same $d$. The three-dimensional argument works under $H_d$ by the identical one-link comparison. With $q_3$ the right side of its Eq. (1) at $u=3d$ and degree constant $C_{24}$,
$$
 \frac{1}{Z_m}\int (1-\Phi) H_d e^{-\beta E}\,dU
 \le \frac{N q_3}{1-2q_4}.                                            \tag{2}
$$
For $d=N^{-2/3}$ the bound is $e^{-c'N\log N}$; for $d=1/(2N^2)$ it is $e^{-c'N^3\log N}$. Both statements are asymptotic. Equation (2) takes the supremum over **all** weighted source degrees and orthonormal frames *inside* the integral, including gauge-dependent choices. The fieldwise normalized covariance of the excluded set need never be evaluated. For a fixed degree $2j$, polynomially bounded external rows cost their norm product and $d^{-j}$. Two independent histories cost the product of their own clipped normalizations. Thus (1)–(2) independently give all absolute normalization and source bounds used for the shrinking-window trace-state, current and ordered ghost estimates. Neither probability requires a simulation or a positivity assumption on the excluded vacuum.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/15
[slice]: positive_slice_ward.md
[link]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7edf83203d21f2ba98f3566d86c5d56dca80c5e4/n1/research/openai_november_reproduction_20261201/majorana_elimination/ward_full_haar_plaquette_response.md
[kinetic]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7edf83203d21f2ba98f3566d86c5d56dca80c5e4/n1/research/openai_november_reproduction_20261201/majorana_elimination/marked_kinetic_lower_tail.md
[source]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7edf83203d21f2ba98f3566d86c5d56dca80c5e4/n1/research/openai_november_reproduction_20261201/majorana_elimination/all_period_clipped_normalization.md
