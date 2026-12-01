# Independent review of plaquette charges after backtrack cancellation

Issue 85, pure Yang–Mills. Distinct AI review by OpenAI Codex for Li Botao. I ran Lean 4.32.0 on `OctoberRibbonFaces.lean` at SHA-256 `5bf8d8fff815b0b0388552dc528223d4435b1ddc705b84f6510aee4f8ea103cc`. The directed-face equality and the unreduced walk inequality each report only `propext`, `Classical.choice`, and `Quot.sound`. The following calculation proves the reduction for surviving occurrences. [October path conventions](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Lattice/Path.lean#L68-L113) · [Ribbon bound](walk_ribbon_comparison_review.md)

For a positive $i$ step from $z$ let $A=U(z,i)$, $B=U(z+\mathrm{step}\,j,i)$, and let $t(y)=U(y,j)$ be the transverse link. The positive face word is $P=A t(z+\mathrm{step}\,i) B^{-1}t(z)^{-1}$. For the negative step from $z+\mathrm{step}\,i$ the word is
$$
 A^{-1}t(z)B t(z+\mathrm{step}\,i)^{-1}=A^{-1}P^{-1}A .
$$
Both chords therefore equal the chord of the original square based at $z$. The base is the stored positive-link base `(d.used y).1` at directed starting vertex $y$. For $i=j$ the square is the identity.

Write the walk as a prefix, a step $d$ and its reverse, and a suffix. If the prefix ends at $y$, the two reads are $d.\mathrm{read}(U,y)$ and its inverse, and the suffix starts at $y$ again. On the translated boundary they are the same inverse pair based at $y+\mathrm{step}\,j$. Deleting the two steps leaves the initial and terminal transverse links, both boundary transports, and every surviving starting vertex unchanged. Iteration covers inverse pairs exposed by earlier deletions.

Explicitly, let $q$ be the original final vertex, $T_U$ the lower transport, and $T_{U(\cdot+\mathrm{step}\,j)}$ the transport starting at the same coordinate in the translated link array. For surviving indices $k$ of a free reduction, write $d_k$ for the directed step and $y_k$ for its **original** starting vertex. Applying the ribbon inequality to the reduced word gives
$$
 \operatorname{chord}\!\left(T_U t(q)T_{U(\cdot+\mathrm{step}\,j)}^{-1}t(x)^{-1}\right)
 \le \sum_{k\;\mathrm{retained\ steps}}
 \operatorname{chord}\!\left(\operatorname{travel} U\,(d_k.\mathrm{used}\,y_k)_1\,
             (\operatorname{square}\ d_k.\mathrm{dir}\ j)\right).
$$
Here $x$ is the original start. A left-to-right stack fixes the surviving indices if they are to be recorded. For example, either outer occurrence can survive in $d,d^{\rm rev},d$, and both begin at the same vertex. The upper path traverses the translated array once, equivalently the original array from $x+\mathrm{step}\,j$.

**Strict test.** Choose four distinct axes $i,k,m,j$ and start at zero. In the word $(+i,+k,-k,-i,+m)$ assign quaternion units $I,J,K$ to the lower forward links and $J,I,1$ to their three $j$-translates, respectively. All other links equal one. With $IJ=K=-JI$, the two boundary products are $IJJ^{-1}I^{-1}K=K$ and $JII^{-1}J^{-1}=1$. Each of the five original face words has zero real part, hence chord $\sqrt2$. After the nested cancellations the sole surviving $+m$ step begins at zero. The charge falls from $5\sqrt2$ to $\sqrt2$, exactly the unchanged ribbon chord.

I also enumerated all 4,681 four-axis signed walks of length at most four on a quaternion-valued link field. Of these, 1,480 shortened. Both exact boundary products, the endpoint, all surviving starts on both copies, and the square chord at every retained positive-link base passed.
