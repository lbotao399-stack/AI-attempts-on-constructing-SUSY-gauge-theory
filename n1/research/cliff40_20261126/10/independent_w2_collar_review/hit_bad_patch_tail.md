# Conditional bad-patch clusters: overlap loss on stride-3 W2 patches

This is a deterministic geometry calculation plus a probability implication. It assumes a joint rare-event estimate that has **not** been proved for the actual normalized law. It is not the W5 rooted bound on original activity labels.

## Exact overlap geometry on the unwrapped lattice

Use patch index $u\in\mathbb Z^4$, physical translation $3u$, and $P=[0,8]^4\cap\mathbb Z^4$. The full one-hop footprint $X$ adds points having precisely one coordinate equal to -1 or 9 and the other three coordinates in [0,8]. For interior boxes, $P\cap(3d+P)\ne\varnothing$ iff all $|d_j|\le2$. For full footprints, overlap holds iff all $|d_j|\le3$ and at most two coordinates have $|d_j|=3$. Each extreme coordinate forces one of the two sites in the intersection representation to use its one-coordinate collar allowance; two extreme coordinates can use one allowance each. Beyond 3 in any coordinate the bounding intervals are disjoint. Therefore the overlap graph degrees are 624 for interior boxes and $625+1000+600-1=2224$ for full footprints.

Residues of the four patch indices mod 3 (interior) or mod 4 (full) are explicit proper colorings, with respectively 81 and 256 colors. The interior value is optimal by the clique $\{0,1,2\}^4$. No claim of optimality for 256. The result is seam-free; on a torus the same simplicity requires compatible periods or a separate wrapping-aware proof. If the joint estimate requires positive separation beyond disjointness, use a larger spacing: indices of one mod-t class have fine max-distance separation at least $3t-10$ between their full footprints. For example, a required fine distance $L>2$ is ensured by $t=\lceil(L+10)/3\rceil$, at cost of $t^4$ colors. Use the actual dependence sets when they extend beyond the collar.

## Conditional joint bound and rooted cluster tail

Assume uniformly over the relevant base conditions and normalized law that for **every** deterministic finite subset of $k$ mutually separated patches, the probability they are all bad is $\le p^k$. The separation must match the coloring used here. Marginal smallness, or pairwise correlation control, does not imply this. For example, one common Bernoulli bad event across the lattice obeys all marginal bounds $p$ and instead yields every joint probability $p$.

For any deterministic connected $n$-patch animal $A$, at least $\lceil n/\chi\rceil$ of its patches are in a single color class. Thus the probability $A$ is all bad is at most $p^{\lceil n/\chi\rceil}$. Counting animals containing a fixed patch: choose a deterministic ordered spanning tree (e.g. BFS tie-broken by the fixed order of neighbor offsets), encode its plane rooted tree structure and its $n-1$ offsets. This is injective from animals into codes, so there are at most $\mathrm{Catalan}_{n-1}\Delta^{n-1}\le(4\Delta)^{n-1}$, where $\Delta$ is the overlap degree. Any connected bad component of size at least $n$ containing the root patch has an $n$-patch rooted subtree. Hence
$$
  \Pr(|K_{\mathrm{root}}|\ge n)\le
  (4\Delta)^{n-1}p^{\lceil n/\chi\rceil}.
$$
For a fine-site root, union over at most 189 full-footprint patches or 81 interiors. No independence between colors is assumed or needed.

More generally, if a deterministic per-animal price grows at most $e^{An}$, the estimate of the rooted weighted animal sum is finite whenever $4\Delta e^A p^{1/\chi}<1$. E.g. for a raw spatial cover price $e^{\kappa\,\mathrm{coverNumber}(B,\cup_{u\in A}X_u)}$, taking $A=12393\kappa$ is safe for the full geometry (the union is connected), or $A=9\kappa$ when $B\ge5$ in the same fine lattice: one radius-5 max ball covers each patch, and the centers can be joined along an animal tree using at most 9 fine max-adjacency steps per edge. These are conservative sufficient criteria, not lower bounds on the physically required tail. Numerically with $A=0$ alone the sufficient allowable $\log_{10}p$ is below -275.177 for interiors and -1010.994 for the full collar. Any positive $A$ subtracts $\chi A/\ln 10$. A useful proof would need a stronger animal-level suppression, a smaller effective overlap dependency, much stronger quantitative tails, or a tighter weighted counting organization.

## Why this is not closure

Badness here is an event, not a regular activity: no derivative of an eligibility indicator was taken. The normalized law, actual read radii, original labels, ordered source marks, coefficient and restoration costs are not enclosed. Even establishing the stated $p^k$ assumption plus the animal tail does not imply the W5 inequality; it only supplies one possible input to a valid decomposition with support weights and complete norm prices.

Reproduce: `python3 hit_bad_patch_tail.py` independently enumerates each possible relative shift in [-3,3]^4 for both geometries and checks the colorings.
