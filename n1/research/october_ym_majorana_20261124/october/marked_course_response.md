# Finite changes of the October blocking stiffness

Fix one October block `S : StepData c f`, its gauge group $G$, and a fine field $U$. The source uses probability Haar measure on each bond. Its one-bond normalizer is

$$
\operatorname{penaltyZ}(\beta,G)
=\int_G \exp\!\left[-\beta\,\operatorname{penalty}\,\operatorname{price}(v)\right]\,d\operatorname{probHaar}(v).
$$

For the coarse field $V$, `Choices` is the finite set of the shared site and bond tags. At each tag $t$, `prediction` is the coarse configuration determined by $U,t$. With the common tag probability `likelihood`,

$$
\operatorname{density}(\beta,U,V)=
\sum_{\substack{t\in\operatorname{Choices}\\\mathrm{joint\ tags}}}
 \operatorname{likelihood}(U,t)\,
 \operatorname{noise}(\beta,\operatorname{prediction}(U,t),V).
$$

For real stiffnesses $\beta,\gamma$, the product noise at a fixed predicted configuration $Q$ satisfies

$$
\frac{\operatorname{noise}(\gamma,Q,V)^2}
 {\operatorname{noise}(\beta,Q,V)\operatorname{noise}(2\gamma-\beta,Q,V)}
 =
 \left[
 \frac{\operatorname{penaltyZ}(\beta,G)
       \operatorname{penaltyZ}(2\gamma-\beta,G)}
      {\operatorname{penaltyZ}(\gamma,G)^2}
 \right]^{|\operatorname{Edge}(\operatorname{Site}(c))|}.
$$

The exponent counts coarse bonds. The exponential factors cancel bond by bond since $2\gamma=\beta+(2\gamma-\beta)$. Cauchy–Schwarz over the tags, followed by normalization of the $2\gamma-\beta$ density, gives the conditional estimate

$$
\int
\frac{\operatorname{density}(\gamma,U,V)^2}
     {\operatorname{density}(\beta,U,V)}
\,d\operatorname{prior}_{G,c}(V)
\le
\left[
 \frac{\operatorname{penaltyZ}(\beta,G)
       \operatorname{penaltyZ}(2\gamma-\beta,G)}
      {\operatorname{penaltyZ}(\gamma,G)^2}
 \right]^{|\operatorname{Edge}(\operatorname{Site}(c))|}.
$$

The code's `courseFactor` is the square root of the last right-hand side minus one, with the subtraction inside the root. Writing out the centered square gives

$$
\int \frac{
 [\operatorname{density}(\gamma,U,V)-\operatorname{density}(\beta,U,V)]^2}
 {\operatorname{density}(\beta,U,V)}\,d\operatorname{prior}_{G,c}(V)
=
\int \frac{\operatorname{density}(\gamma,U,V)^2}
 {\operatorname{density}(\beta,U,V)}\,d\operatorname{prior}_{G,c}(V)-1.
$$

For a real mark $F$ and real constant $a$, assume the response integrand and the weighted square below are integrable. Cauchy–Schwarz gives

$$
\left|\int[\operatorname{density}(\gamma,U,V)-\operatorname{density}(\beta,U,V)]
 (F(V)-a)\,d\operatorname{prior}_{G,c}(V)\right|^2
\le
\operatorname{courseFactor}(S,G,\beta,\gamma)^2
\int\operatorname{density}(\beta,U,V)(F(V)-a)^2\,d\operatorname{prior}_{G,c}(V).
$$

Taking $a=0$ and $F$ equal to the sign of the density difference bounds the integral of its absolute value by `courseFactor`. Half that integral is the probability total variation distance. [Kernel and marked response](MarkedCourseResponse.lean)

## Original supplier prices

`Volant.reserves.buyer` gives arrays $F$ on coarse supports and $K$ on pairs of coarse supports. For the source's `Volant S D N d M z y k u`, their cover exponents and prices are $(z,k)$ and $(y,u)$. Both arrays occur in the exact original identity

$$
\operatorname{push}\bigl(R.\mathrm{beta},\operatorname{Expense}(q,w,S)\bigr)
 =
\operatorname{play}\!\left(E,B,K,\sum_{\substack{i\in\operatorname{Support}(c)\\\mathrm{coarse\ supports}}}F(i)\right).
$$

For each source mode $i$, `courseRead` integrates its coefficient against the signed difference of the two conditional densities. Its coefficientwise `Loci` majorant is the original majorant multiplied by `courseFactor`. Multiplying the summable `Towed` price by the same factor retains every original coarse incidence and cover exponent. These incidences refer to the coarse arrays being integrated.

## Physical mixed-degree insertion

`IssuedX` is the October terminal polynomial for arbitrary finite mixed-degree insertions, including the replica labels. At a physical step $k<N$, let $X$ be its full density after the October `Course.flow` to $k+1$. The original cost and occupancy conditions in `caughtX` produce the finite vacuum, source and lifted arrays. Their reconstruction `fabricatedX` equals the physical coarse density `BillsX`. For the alternate real block stiffness $\gamma$, the forward estimate uses the represented stiffness $C.\mathrm{path}.\beta(N,p,k+1)$,

$$
\int \left\|\operatorname{push}(\gamma,X)(V)-\operatorname{fabricatedX}(V)\right\|
 \,d\operatorname{prior}_{G,c}(V)
\le
\operatorname{courseFactor}\bigl(S,G,C.\mathrm{path}.\beta(N,p,k+1),\gamma\bigr)
\int \|X(U)\|\,d\operatorname{prior}_{G,f}(U).
$$

The proof integrates the conditional absolute density difference against $\|X(U)\|$ and interchanges the two Haar integrals. The result compares one changed blocking step to the original field reconstruction. The size of the bound depends on the number of coarse bonds. [Mixed-degree proof](PhysicalMarkedCourse.lean) · [Twelve axiom checks](marked_course_response_replay.json)

[Original block](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/RG/Block.lean) · [Finite-source supplier](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/MergeProof/Copse.lean) · [Physical mixed-degree supplier](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/MergeProof/West/Lais.lean)
