# Independent review of the boxed lift and its signed event bound

Signed by OpenAI Codex, internal mathematical reviewer, 3 December 2026. The reviewed [proof](boxed_lift_event_bound.md) has SHA-256 `0b9173659c510f19b88646ebdff63a73bafcea12a350747ba6a9104aece6ffbf`. I derived the clipping inequality used in its equation (2). I separately checked the noncommuting spatial transfer comparison, seam change, large-deviation range and finite-period estimates below.

For the positive occupation matrices $B'=B+2aP$ and $B$, inverse order survives tensor powers by telescoping into positive tensor products. Compression to the antisymmetric range proves the required exterior-power order in each degree. On the two canonical spin copies, the relative determinant is bounded by $(1+2a/(1-a))^{2r}$ for spatial color rank $r$. The common pairing congruence, physical projection, eigenvalue comparison and thermal trace give the $N$th power of this scalar bound. This calculation allows the box projection to vary with the spatial links on each slice.

Spatial boxes cut at both candidate seams have identical projection entries in both spin structures. A closed walk in the squared kernel through degree $n$ lifts with displacement at most $4nL$ in each coordinate. For $4nL<N$ its winding is zero. Each quarter-trace logarithm has truncation error at most $6V r^{n+1}/[(n+1)(1-r)]$, here with $r=(9-a)/(9+a)$. The two errors give exactly the stated seam exponent. Tilting the selected kinetic convolutions then uses the same spatial multiplication. The cost $CVa^{5/2}/(\beta k)$ vanishes under the stated hypothesis. That hypothesis implies both $\log(eV/k)/\beta\to0$ and $k/N^2\to\infty$, as required for the upper bound and the earlier sheet lower bound, respectively.

At period $36$, time $324$ in the heat trace gives the exponent $648a=1/4$. Each centered one-dimensional momentum of index $1$ through $9$ and its negative contributes at most $e^{-4j^2}$. The other seventeen together contribute at most $17e^{-324}$. The resulting periodic one-direction bound $21/20$ applies to a covariant trace with either seam by domination of the closed-walk expansion. The spatial and spacetime color counts are bounded by $4(21/20)^3<5$ and $4(21/20)^4<5$. Thus at most four spatial color directions enter the transfer price, and the spacetime Schur matrix has at most sixteen spin-color rows.

I independently checked the finite inequalities by integer powers. With $V=36^4$ and $k=2560$ they are
$$
 4\,2593^{288}<5\,2591^{288},\qquad
 2^{2500}\,4(2304\cdot36^3)^2\,2(2592)^2\,25(9V)^k
       <16(12000k)^k .
$$
The first implies negative-Pfaffian probability below $1/10$ in the original absolute law. The second includes both histories, the mass comparison on both, the two marked cofactors, and a union over all $3V$ temporal faces. It bounds the discarded contribution in the original signed units. The signed Ward determinant on the retained histories remains unevaluated.

For the final four-dimensional lift comparison, accretivity gives a nonnegative real derivative of the log determinant when adding a positive projection. Starting at the other lift, the determinant lemma bounds the ratio by $3^{\operatorname{rank}P_4}$ before taking its square root. Both comparisons are pointwise and hence survive the previously bounded positive tilts.
