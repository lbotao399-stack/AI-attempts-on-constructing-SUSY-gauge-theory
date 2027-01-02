# The flagship article: maintenance standard

`paper/flagship/` holds the one human-readable article on the construction of four-dimensional
N = 1 SU(2) super Yang–Mills theory. Everybody maintains this article. Do not start a parallel one.
Earlier texts (the 30-page draft of #2036, the 172-page text of #2008) are sources, not alternatives.

These requirements come from the project owner (30 December 2026). A change to the article that breaks one of
them is not merged.

## 1. Form

1. The compiled PDF has **110 to 140 pages** (with 20 to 35 figures illustrating the lattice geometry, operator orderings and renormalization-group steps, plus self-contained background/convention blocks), references and appendices included. `build.py` fails outside this range.
2. It is a manuscript that can be submitted to a journal: title, abstract, numbered sections, theorems, proofs,
   figures with captions, bibliography. No project history, no scores, no gate or task numbers, no file names in the
   running text. Links to the repository are links with a readable text.
3. Language and layout follow the owner's paper *Holomorphic Feynman diagrams in four dimensions and the quantum BPS
   ring* (`quantum-lifts-results/paper`): short declarative sentences, the physical question first, then the
   computation, displayed formulas that carry the argument.

## 2. Reader

1. The reader knows quantum field theory and supersymmetry at the level of a graduate course.
2. The reader has **no** background in lattice gauge theory or axiomatic quantum field theory. Each notion
   (link variable, Haar measure, overlap operator, blocking, polymer expansion, reflection positivity,
   Osterwalder–Schrader reconstruction, ...) is explained where it is first used.
3. The reader has **not** seen the November 2026 manuscripts of OpenAI on Yang–Mills theory, QCD and chiral SU(5).

## 3. Content

1. **No defensive writing.** State what is proved, under which hypotheses, and prove it. Hypotheses belong into the
   theorem. Do not comment on what the text does not do, on doubts, on reviews, or on how the text was written.
2. **No dependence on the November manuscripts.** They may be cited as literature. No theorem, lemma or estimate is
   taken from them unless the repository contains its own complete proof; then the article cites that proof.
3. **The subject is the construction**: how the breaking of supersymmetry is controlled together with the
   renormalization group, and the Ward identities and quantum equations of motion that result.
4. **Lemmas of pure control may be omitted.** If a proof is long and teaches nothing, state the lemma, give the idea
   in a few lines, and say where the complete proof is: `\lean{...}` for a theorem checked in Lean, `\repo{...}{...}`
   for a complete written proof in this repository. The target of such a link must contain the complete proof.
   Every statement of the article has a proof in the text or such a link.
5. No statement is stronger than its proof. If a gap is found, the statement is corrected first and the gap is then
   closed.

## 4. Notation

The conventions are those of the owner's knowledge base (Weinberg–Srednicki). They are collected in Appendix A of the
article and in [`NOTATION.md`](NOTATION.md). A symbol has one meaning in the whole article. All macros are in
`preamble.tex`; sections define none.

## 5. Procedure

1. Sources: `main.tex`, `preamble.tex`, `chapters/`. Build and check with `python3 -I paper/flagship/build.py`.
   It checks the page range, undefined references, that each link into the repository has a target, and that each of
   the 30 steps of `paper/claims.json` is stated exactly once (`\step{..}`).
2. When a proof becomes a Lean theorem, replace the link and update Appendix B in the same pull request.
3. When a result in the repository changes a statement of the article, the article changes in the same pull request.
4. The PDF is rebuilt and committed with every change of the sources.
