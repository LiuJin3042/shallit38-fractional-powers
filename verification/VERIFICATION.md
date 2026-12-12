# Verification of the release

**Date:** 12 December 2026 · **Version:** v1.0 · **Verdict: the mathematics and the formalisation check out; no fatal error or gap was found.**

This directory contains an independent verification of the paper and of the Lean development in
[`../formalization/`](../formalization/). "Independent" means: five verifiers worked from the
original definitions and from the primary sources, wrote their own programs, and did not rely on the
authors' checking scripts or on any earlier internal audit. All conclusions below were re-derived
from scratch.

The full reports are in [`reports/`](reports/); the fresh re-run logs of the release verification
scripts are in [`logs/`](logs/). A Chinese consolidated report is included as
[`verification-report-zh.md`](verification-report-zh.md).

## 1. Verdict summary

| Claim | Verdict |
|---|---|
| The paper's mathematics (all sections) | **Correct.** No fatal error, no missing argument. A handful of minor wording improvements only (see §4). |
| Lean formalisation is genuine, non-vacuous and faithful to the paper and the original problem | **Yes.** Kernel-checked by Lean's kernel, `leanchecker` and the independent kernel Nanoda; statements match the paper; the formal definition is proved equivalent to the original $y^ey'$ definition. |
| The complete classification answers the original Problem 38 | **Yes**, under both readings of the alphabet quantifier (see the paper §1 and §8). |
| Originality claim ("fills the last open window") | **Consistent with the literature as of 2026-12-12.** The universal reading was previously answered (negatively) in Ferudun's unrefereed preprint; the fixed-alphabet classification outside the window is also from that preprint; the new content is the window proof, the complete assembly and the formalisation. |

## 2. What was checked

### 2.1 The original problem (primary source)

- Shallit's Problem 38 was extracted verbatim from the publisher's PDF of Oberwolfach Report 37/2010
  (*Mini-Workshop: Combinatorics on Words*, DOI 10.4171/OWR/2010/37), PDF page 37 = printed page 2231,
  and is reproduced in [`../paper/OWR-problem-38-excerpt.md`](../paper/OWR-problem-38-excerpt.md).
  The quantifiers are: $\alpha>1$ non-integer (no upper bound); $P$ finite or infinite; patterns
  non-empty; matching non-erasing; the alphabet reading is genuinely unspecified in the statement.
- The UnsolvedMath entry OWR-4425-012 exists but is a machine-cleaned paraphrase with a stale
  literature review; it was not used as a source.
- The cited preprint of A. Ferudun (Zenodo DOI 10.5281/zenodo.23486814, 20 October 2026) was
  downloaded and read. It is real, unrefereed, AI-assisted, and hosted on the author's personal
  preprint site. Its Theorem 1.2 gives the universal-reading negative answer, and its Theorem 1.3
  gives the fixed-alphabet classification except the window $2-2^{-16}<\alpha<2$, which it
  explicitly leaves open (§"the window stays open", Remark 6.2). The paper's attributions to it
  are accurate.

### 2.2 The mathematics

| Section | Independent check | Result |
|---|---|---|
| §1–§2 (definitions, closure lemma, embedding) | literal $y^ey'$ definition vs the period/slice condition: 33,856 exhaustive + 68,000 randomised (word, α) pairs; closure lemma and alphabet embedding checked semantically | 0 mismatches; correct |
| §3 (gap-lifting construction) | independent implementation of $L$, $F$, the local checks (156/69 and 228/87 keys, 0 collisions, 0 short squares); the lifting lemma checked on all 612 gap words with $|U|\le 18$ (complete enumeration) plus words up to $|U|=338$; the covering argument verified by actually building $U, x=UW, F(x)$ for 66 values of $\alpha\in(2-1/27,2)$, with exact rational brute force | 0 counterexamples; correct |
| §4 (finite certificates, $(4/3,63/32]$) | tables parsed out of the document and recomputed with exact fractions by two independent algorithms; cross-checked against Ferudun's Prop. 6.1 | all 8 rows exact; intervals tile correctly; correct |
| §5 (α>2, binary construction) | independent re-derivation of criterion (4), $\mu/\sigma$, the $C_3\Rightarrow C_c$ lifting lemma, the length lemma and the three case analyses; ≈1,037,000 exact-arithmetic assertions | 0 failures; correct |
| §6 (small alphabets, universal reading) | unary/binary cases and the universal-reading arguments checked directly, including the short direct proof | correct |
| all sections | every numerical table in the paper re-derived by an independent program (`formalization/table_check.py`) | agrees |

### 2.3 The formalisation

- `Complete.lean` (SHA-256 `B5755845E9ED7282BF383E71D195525828E6F1E6C3791756D8FBBB52A149C21A`)
  compiles with `-DwarningAsError=true`; all **16/16** `#print axioms` reports are exactly
  `[propext, Classical.choice, Quot.sound]`.
- The archived proof export `complete.ndjson` (SHA-256
  `9D692116D16767A92FBB4DA4FA28E967E8980BB1E982FD772878B2E8BF6106BA`, 50,633,785 bytes) is
  accepted by **`leanchecker`** and, independently, by **Nanoda**, which checks 10,002 declarations
  with no errors.
- A fresh re-export of `Complete.lean` using the release's exporter reproduces the archived
  `complete.ndjson` **byte-identically**.
- Negative controls: a deliberately corrupted proof item is rejected by Nanoda (exit 101); changing
  a single letter of the Leech substitution, a seed word, or a decoder table entry makes Lean fail at
  a `decide`/`localTest` step. This shows the finite certificates are genuinely computed by the
  kernel, not assumed.
- The statements were checked against the paper: `SourceAudit.Original` is exactly the original
  $y^ey'$ definition and `SourceAudit.bridge` is a proved theorem (∀α, x equivalence);
  `Circular.fixed` states the full fixed-alphabet classification with `Allowed(s,α)`; `fixed_no`
  covers arbitrary variable alphabets and arbitrary (even infinite) pattern sets;
  `universal`, `infinite_no`, `empty_yes`, `unary`, `two`, `binary`, `high` cover the remaining
  cases. No discrepancy between paper and formalisation was found.
- No `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `opaque`, `constant`,
  `@[implemented_by]` or `@[extern]` occurs; the only Mathlib imports are standard.
- Toolchain hashes (Lean 4.37.0-rc2 binaries, Mathlib archive, `lake-manifest.json`) match
  `environment.txt`. (The Mathlib git commit id itself cannot be re-derived because no `.git`
  directory is shipped; the archive hash and the build output are consistent.)

## 3. How the verification was organised

Five independent verifiers, each writing its own code and taking the primary sources directly:

1. **Core mathematics** — Sections 3 (gap-lifting construction), independent scripts `t1`–`t9`.
2. **Definitions, finite certificates, threshold** — Sections 1–2, 4, 6 and scope.
3. **α>2 and quantifier readings** — Sections 5–6, ~1,037,000 exact assertions.
4. **Formalisation audit** — Lean statements, kernel evidence, hashes, corruption controls.
5. **Literature and priority** — primary source, Ferudun preprint, prior art, novelty.

The full reports are in [`reports/`](reports/):

- [`reports/math-core-report-zh.md`](reports/math-core-report-zh.md) — construction (Chinese)
- [`reports/math-edges-report.md`](reports/math-edges-report.md) — definitions, finite certificates, threshold
- [`reports/math-complete-report.md`](reports/math-complete-report.md) — α>2, small alphabets, universal reading
- [`reports/lean-audit-report.md`](reports/lean-audit-report.md) and
  [`reports/lean-audit-evidence-summary.txt`](reports/lean-audit-evidence-summary.txt) — formalisation audit
- [`reports/literature-report.md`](reports/literature-report.md) — literature and novelty

## 4. Minor issues found (none affect correctness)

1. The earlier version's title ("complete classification") did not spell out its scope
   ($s\ge3$, $1<\alpha<2$); the current paper states all scope conditions explicitly.
2. A few inequalities are compressed in the Chinese proof (constants $cP/3<L$ and
   $1/\delta<n+1\le 2N$); the English paper spells them out.
3. The shipped `verify.ps1` forbidden-token scan does not literally list `opaque`, `constant`,
   `@[implemented_by]`, `@[extern]`, `partial`; a broader independent scan finds none of them.
4. The Mathlib commit id in `environment.txt` cannot be independently re-derived from the shipped
   toolchain (no `.git`); the archive hash does match.
5. In the binary-part paper version, the one-letter table row says "every non-integer $\alpha$"
   although the positive result also holds for integer $\alpha$ (irrelevant: the problem excludes
   integer $\alpha$).

## 5. Limitations

- Verification is relative to the formal definitions, which were independently checked against the
  original problem statement; it is also relative to the trust in the Lean kernel, Mathlib and the
  toolchain binaries.
- The formalisation and the independent checks cannot certify literature priority. The statement
  "no earlier published proof of the window was found" is a search result, not a theorem.
