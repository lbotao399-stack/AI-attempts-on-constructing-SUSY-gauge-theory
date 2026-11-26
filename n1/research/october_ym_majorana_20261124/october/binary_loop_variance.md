# Exact variance retained by translated October loop noise

For a simple loop of $l$ distinct edges at final stiffness $z$, condition on its tagged prediction. The observed holonomy then has a translate of the original central convolution density $K_z^{*l}$ relative to probability Haar. Write $k$ and $q$ for two such translates. The maximum retained fraction of the variance of a real input mark, over all priors on the predicted holonomy and all marks of finite nonzero variance, equals
$$
 1-\min_{k,q}\int\frac{2k(v)q(v)}{k(v)+q(v)}\,dv .                         \tag{1}
$$
The maximizing pair uses antipodal quaternion predictions in the fundamental group, and orthogonal quaternion predictions for its adjoint quotient. This bounds any physical incoming probability after its original tag mixture. Attainment in (1) is for freely chosen predicted holonomies. A prescribed contractible loop in the physical gauge history can have fewer attainable prediction laws. [October reduction and source conventions](local_noise_information.md)

**Two-point reduction.** Center the real input mark $A$ under its probability $P$. Couple the two measures $A_+\,dP$ and $A_-\,dP$ of equal total mass, where $A_+=\max(A,0)$ and $A_-=\max(-A,0)$. Write $a>0$ and $-b<0$ for the two mark values in a coupled pair. Multiply the coupling measure by $1/a+1/b$ and, given that pair, draw its positive state with probability $b/(a+b)$ and its negative state with probability $a/(a+b)$. The two marginals reconstruct exactly the positive and negative parts of the original state probability. Include the original zero-mark states as singletons. Each mixture component has mean mark zero. Draw the observation from its original row given the input. Revealing the pair along with the observation increases the squared norm of the conditional mean by orthogonal projection. The within-pair variances average to the original variance. A bound valid for every binary input thus holds for every input.

For two translated rows of prior weights $p,1-p$, the conditional variance formula for a binary observation model gives the retained fraction
$$
 1-\int\frac{k(v)q(v)}{p k(v)+(1-p)q(v)}\,dv .
$$
Indeed the two posterior weights are $pk/(pk+(1-p)q)$ and $(1-p)q/(pk+(1-p)q)$, and the variance of a two-valued mark equals their product times the squared difference of its values. The integral is convex in $p$ and invariant under $p\mapsto1-p$: a Haar isometry exchanges the two predictions and their radial densities. It attains its minimum at $p=1/2$. Conversely choose the optimizing pair with equal probabilities and opposite marks to obtain equality.

The function $2ab/(a+b)$ vanishes on both coordinate axes and has nonnegative mixed derivative $4ab/(a+b)^3$ on the positive quadrant. Its integral is a positively weighted integral of the measures of intersections of a superlevel set of $k$ and a superlevel set of $q$, allowing different levels. This follows by integrating the mixed derivative first on the rectangle $[0,a]\times[0,b]$ and then using Tonelli. The central convolution density is nonincreasing in spherical distance to its center (projective distance for the folded law). In fact the convolution of two such densities is an integral of intersections of two superlevel caps. Conditional on the radius of the projection into the centers' plane, each cap gives an interval of fixed length on a circle; its intersection with the other interval is nonincreasing in the center distance up to the diameter. For the folded law use the circle modulo $\pi$. Iterating proves radial monotonicity for every $l$. The same two-cap calculation therefore minimizes the harmonic overlap in (1) at opposite centers of the relevant circle. For the original shared-tag transition one may take the conditional mean of the input mark at the predicted holonomy first. This reduces its variance and leaves its conditional mean given the observed holonomy unchanged.

At $z=183/50$, $l=4$, the sharp fractions (1) satisfy
$$
 \frac{98308}{10^6}<1-\min\int\frac{2kq}{k+q}<\frac{98309}{10^6}
 \quad\text{(fundamental)},\qquad
 \frac{504}{10^6}<1-\min\int\frac{2kq}{k+q}<\frac{505}{10^6}
 \quad\text{(adjoint)}.
$$
Thus a single adjoint terminal plaquette retains less than $505/10^6$ of the variance of each bounded four-origin Ward mark under **any** incoming positive envelope at this outgoing stiffness.

**Rational integral.** The equal-weight fraction is the Haar integral of $[(k-q)/2]^2/[(k+q)/2]$. Use the [October character series](../wilson/averaged_gap/terminal_cycle_sources.md) for $k$ and $q$ through dimension seven. After downward rational rounding, the omitted and rounding errors in each density total less than $10^{-9}$ in supremum norm. In the fundamental case the second coordinate is the negative of the first. In the adjoint case it is the orthogonal second coordinate in a quaternion. In both cases the absolute deviation of the mean of the two densities from one is below $1/10$, and half their difference has absolute value below one. The reciprocals of those means can therefore be expanded through degree eight with error below $(10/9)10^{-9}$. Rounding the two inputs contributes less than $4\cdot10^{-9}$ to the integrand. The projection of Haar onto the first two coordinates is uniform area on the unit disk, with even moments
$$
 \mathbb E[u_1^{2i}u_2^{2j}]
 =\frac{(2i)!(2j)!}{4^{i+j}i!j!(i+j+1)!}
$$
for nonnegative integers $i,j$; moments with an odd exponent vanish. Integrating the resulting polynomial gives the two strict rational enclosures. [Exact replay](check_binary_loop_variance.py) · [Independent checks of the translated rows and Fourier bounds](local_noise_information_review.md)
