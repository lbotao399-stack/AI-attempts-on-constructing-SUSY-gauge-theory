# Any independently gauge-symmetric small spatial block proposal has an overlap obstruction

Use the original temporal-gauge chart of [the Wilson likelihood](WARD_NATIVE_RELATIVE_LIKELIHOOD.md). The target \(\mu_\beta\) in this theorem is the *full positive pure Wilson* measure; signed Wilson–Majorana observables are subsequently inserted with their original complete, undivided AP mark. Let the spatial directed link lines (positive direction, all temporal values in a given line) be partitioned into fixed groups with at most \(B\le N^2/4\) lines each. The groups can have arbitrary shape, disconnect or wind. Assume the positive proposal \(\Pi\) is invariant under the following **extra** gauge action: a separate \(g_{G,x}\in SU(2)\) at each spatial vertex \(x\) for each group \(G\), acting at all times on links of that group by \(U_{x,\mu}(t)\mapsto g_{G,x} U_{x,\mu}(t)g_{G,x+\hat\mu}^{-1}\). The proposal may correlate times arbitrarily. Independent temporal group models with any internal gauge-invariant spatial actions and temporal evolution, with independent or covariantly transforming seams, are included. The proof needs this symmetry, not product factorization. A coupled frame or cross-group gauge interaction which breaks the extra independent action is expressly outside the theorem.

## A boundary face is exactly Haar under the extra symmetry

Call a spatial plaquette *split* if its oriented edges are not all in the same group. Around such a cycle there is a vertex where the two incident edges have different groups. Apply an independent Haar \(g_{G,x}\) just to one of them at that vertex, holding the original link draw fixed. The plaquette product has form \(A g_{G,x}^{\pm1} B\) for fixed unitary \(A,B\), hence is Haar. If a collection of split plaquettes is vertex-disjoint at one fixed slice, choose one such witness vertex and independently randomize each. No chosen group-vertex transformation can appear in another plaquette in the collection. Conditional on the original draw the randomized plaquette products are therefore independent Haar. Because the proposal is invariant under the transformations, so were the original plaquette products on that same slice. This does not assert independence between time slices; the extra transformations are time-independent.

## There are many vertex-disjoint split faces, even for irregular groups

At each fixed first spatial coordinate, regard all direction-1 links at that coordinate as sites of the two-dimensional transverse periodic grid. A group occupies a subset \(A\) of at most \(B\) sites in that grid. For \(0<|A|\le N^2/4\), its edge boundary obeys \(|\partial A|\ge4\sqrt{|A|}\). If no occupied row or column is full, the two directed coordinate cycles give at least \(2(r+c)\ge4\sqrt{|A|}\), where \(r,c\) count occupied rows and columns. If a row is full and no column is full, all \(N\) columns have at least two cuts, hence at least \(2N\ge4\sqrt{|A|}\). The case of a full column only is symmetric. If both a row and a column are full, at most \(N/4\) full rows and at most \(N/4\) full columns occur, and the remaining nonempty rows and columns give at least \(3N\) cuts. This argument includes odd periodic grids.

Across all groups the sum of \(\sqrt{|A|}\) in a plane is at least \(N^2/\sqrt B\). Divide the counted boundary edges by two and sum over the \(N\) planes. Every crossing edge yields a distinct split \(12\) or \(13\) spatial face whose two direction-1 edges have different groups. There are at least \(2N^3/\sqrt B\) such faces. A vertex is incident to only eight candidate faces (four in each of the two planes). Greedy removal of all faces sharing a vertex with a chosen one removes at most \(32\) on each step, so there is a collection of size
\[
 J\ge N^3/(16\sqrt B)
\]
of mutually vertex-disjoint split faces. It can be fixed deterministically before sampling. The estimate covers rectangular cube tubes, staggered/disconnected groups, arbitrary orientations of the retained faces, and all internal group gauge-invariant interactions. It does not assume a missing global plaquette orientation.

## Relative consequence on the actual target

Let \(X_p=1-\frac12\operatorname{ReTr} U_p\) for this one-slice collection, \(\mathcal E=\{\sum_p X_p\le J/4\}\). Under \(\Pi\) the \(X_p\) are independent Haar deficits of mean one, and \(2^{-X}\le1-3X/8\) on \([0,2]\). Thus
\[
 \Pi(\mathcal E)\le[2^{1/4}(5/8)]^J<(3/4)^J.
\]
Under the actual original pure Wilson law, the per-face pressure bound for \(\beta\ge256\) in [the native likelihood calculation](WARD_NATIVE_RELATIVE_LIKELIHOOD.md) gives \(\mathbb E_{\mu_\beta}X_p<1/8\), independently of orientation and which face was chosen. Hence \(\mu_\beta(\mathcal E)\ge1/2\). If the target is absolutely continuous against the proposal, its exact normalized pure gauge likelihood \(w=d\mu_\beta/d\Pi\) obeys
\[
 \mathbb E_\Pi w^2\ge \tfrac14(4/3)^J .
\]
The same proof works for **any** projection \(\mathbb E_\Pi[w\mid\mathscr F]\) retaining this event. If no absolute continuity holds, direct reweighting of the target is already invalid. For an undivided signed mark \(F\), the corresponding lower bound is \(|\mathbb E_{\mu_\beta}[F1_{\mathcal E}]|^2/\Pi(\mathcal E)\); it is not a relative signed-variance conclusion unless this same native event carries a fixed fraction of the signed mean. This distinction remains important for a small propagated Ward contrast.

This bounds a whole class of proposed single-stage independent sampling repairs, not only the one-orientation tube or one particular time forest. Even \(B\) growing as fast as \(N^2/4\) leaves an exponential one-slice obstruction in the admissible large-cutoff regime. A multistage bridge with actual Wilson conditional refresh, or a coupling of block boundary gauge frames which removes the separate symmetry, is not ruled out. No result about true Wilson integration, score, or the sign of a physical marked current follows from the no-go itself.

## Randomizing the grouping still fails for sufficiently small blocks

For a common upper bound \(B\) covering every grouping of any positive mixture of these proposals, use the single event
\[
 \mathcal E_{\rm all}=\left\{\sum_{p\text{ spatial on one slice}}X_p\le N^3/(64\sqrt B)\right\}.
\]
Every component-specific split-face event contains \(\mathcal E_{\rm all}\), since its tested set has \(J\ge N^3/(16\sqrt B)\) and the other deficits are nonnegative. Thus every component, and hence the entire mixture (with any number of components), gives this very same event probability at most \((3/4)^{N^3/(16\sqrt B)}\). In the target there are \(3N^3\) spatial faces at that slice, each of mean at most \(f_\beta=[48+4\log48+6\log\beta]/(6\beta)\). Markov yields target event mass at least one half if \(384\sqrt B f_\beta\le1\). In particular this holds for any fixed \(B\) eventually or for \(B\) of sufficiently small order \((\beta/\log\beta)^2\). Therefore randomly translating, rotating, or mixing such small independent partitions is not itself a repair of pure-gauge direct likelihood overlap. The common event does not constrain genuine subsequent transition kernels that correlate group boundary frames.

[Exact periodic boundary, packing and gauge-lift replay](check_ward_native_group_gauge_obstruction.mjs).
