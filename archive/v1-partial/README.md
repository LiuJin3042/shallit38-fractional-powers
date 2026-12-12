# Earlier partial version (superseded)

This directory contains the **early, partial** version of the work, kept for provenance.

- It covers only the fixed-alphabet case $s\ge3$ with $1<\alpha<2$ — the sharp threshold
  $\alpha\le 1+1/s$ for that range. It does **not** cover non-integer $\alpha>2$, one- and
  two-letter alphabets, or the cross-alphabet (universal) reading. The document says so itself
  (see the "查新边界" paragraph at the end of `证明.md`).
- `Shallit.lean` is the early Lean development; its content is included verbatim in
  `../formalization/Complete.lean` (namespace `Shallit`), which is the version to check.
- `verification.txt` is the recorded verification output for this early version.

**Use the complete version in [`../../formalization/Complete.lean`](../../formalization/Complete.lean)
and the paper in [`../../paper/shallit-38.md`](../../paper/shallit-38.md).** The complete version
answers the original Problem 38 in full.
