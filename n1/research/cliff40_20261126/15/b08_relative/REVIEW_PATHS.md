# Review receipt path conventions

The component reviews and their receipts preserve the exact reviewed
bytes. Two files were relocated when the complete packet was assembled.
The historical paths in those unchanged bytes resolve as follows,
with every path in this table relative to the packet root.

| Historical path | Published path | SHA256 of the unchanged bytes |
|---|---|---|
| `determinant/relative_gaussian_independent_review.md` | `relative/INDEPENDENT_REVIEW.md` | `50eba0e7e7719efd062044eae602af753b66e63c5dd14cb27898701ac241172b` |
| `determinant/relative_gaussian_review_receipt.json` | `relative/review_receipt.json` | `22843a0cd8d46df6244d4ed544caa901e969d82e69063b8b881d779f74793624` |

The other four hash keys in `relative/review_receipt.json` are
packet-root paths. The basename hashes in
`ward/reviews/ward_remainder_replay_receipt.json` resolve from `ward/`;
that receipt's `review_sha256` refers to its sibling
`WARD_REMAINDER_INDEPENDENT_REVIEW.md` in `ward/reviews/`.
The scope receipt in `ward/reviews/` uses its explicitly written
relative paths. The direct Gram, Ward and determinant component
receipts use their respective component directories.

Scratch-path commands in reviews record their original execution
history. The portable entry point for the assembled packet is:

```sh
python3 -I -B reproduce.py --check
```

Files under each `sources/` directory are exact immutable source
copies. Their internal relative links retain the original commit
and repository-path context recorded in that component's source
registry. Their bytes have not been rewritten for the mirror paths.
